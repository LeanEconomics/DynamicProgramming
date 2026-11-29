/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMBasicModels.Stochastic

/-!
# Growth, labour supply and the transformation to stationary variables

HM, §1.5.2, pp. 32–39. `F` has constant returns to scale: `F(λx, λy) = λF(x, y)` for `λ > 0`.

* (1.33) `Y = A Z̄ F(K/A, L)` (`eq_1_33`); the log-difference of output under the
  difference-stationary process (1.34) is `ln a + ε_t + ln[F(k_t, L_t)/F(k_{t−1}, L_{t−1})]`
  (`eq_1_34`).
* (1.36) ⇒ (1.37), (1.38) (`eq_1_37_1_38`); the marginal products are homogeneous of degree zero:
  `F₁(K, AL) = F₁(K/A, L)`, `F₂(K, AL) = F₂(K/A, L)` (`gr_F1_hom0`, `gr_F2_hom0`); the growth
  factor of capital `g_K = Y/K − C/K + 1 − δ` (`gr_gK`).
* **Trend in hours** (1.40): `g_l = a^ψg_L = 1` iff `g_L = a^{−ψ}`; then `g_Y = ag_L = a^{1−ψ}`
  and `h = C^{ψ/(1−ψ)}L` is constant (`eq_1_40`).
* **Boppart–Krusell (1.41), "if"**: for `u = (Cv(h))^{1−η}/(1 − η)`, `h = C^{ψ/(1−ψ)}L`, the
  partial derivatives (`bk_partials`); along a path with `h` constant, `u_C` falls by the factor
  `g^{−η}` and the marginal rate of substitution grows by `g^{1/(1−ψ)}` (`eq_1_41_if`). The
  converse (Boppart and Krusell's theorem) is cited by the book and not formalised.
* **The stationary system** (1.42)–(1.44) (`eq_1_42`, `eq_1_43`, `eq_1_44`) and its steady state.
  The printed stationary resource constraint `0 = F(k, L) − (1 − δ − a)k − c` has the wrong sign:
  the steady state of (1.44) is `0 = F(k, L) + (1 − δ − a)k − c` (`gr_steady_resource`), and the
  printed equation fails unless `(1 − δ − a)k = 0` (`gr_steady_resource_printed_false`).
* **The detrended problem** (p. 39): along `C_s = A_sc_s`, `A_s = A₀aˢ`,
  `βˢu(C_s, 1 − L_s) = A₀^{1−η}β̃ˢu(c_s, 1 − L_s)` with `β̃ = βa^{1−η}`, and the resource
  constraints correspond (`gr_detrended`). The book's objective `∑β̃ˢc^{1−η}v(1 − L)` drops the
  factor `1/(1 − η)`; for `η > 1` that reverses the ranking of consumption plans
  (`gr_detrended_printed_false`).
-/

namespace HM.BasicModels

open Filter Topology

/-- HM, (1.33), p. 34: with constant returns, `Z̄F(K, AL) = A Z̄ F(K/A, L)` for `A > 0`. -/
theorem eq_1_33 {F : ℝ → ℝ → ℝ} (hF : ∀ l x y : ℝ, 0 < l → F (l * x) (l * y) = l * F x y)
    {A Zbar K L : ℝ} (hA : 0 < A) : Zbar * F K (A * L) = A * Zbar * F (K / A) L := by
  have := hF A (K / A) L hA
  rw [mul_div_cancel₀ K hA.ne'] at this
  rw [this]; ring

/-- HM, (1.34), p. 34: **difference-stationary output.** If `Y_t = A_tF(K_t/A_t, L_t)` (`Z ≡ 1`)
with `F > 0` and `A_t = A_{t−1}ae^{ε_t}`, then
`ln Y_t − ln Y_{t−1} = ln a + ε_t + ln[F(K_t/A_t, L_t)/F(K_{t−1}/A_{t−1}, L_{t−1})]`. -/
theorem eq_1_34 {F0 F1 A0 a ε : ℝ} (hF0 : 0 < F0) (hF1 : 0 < F1) (hA0 : 0 < A0) (ha : 0 < a) :
    Real.log ((A0 * a * Real.exp ε) * F1) - Real.log (A0 * F0) =
      Real.log a + ε + Real.log (F1 / F0) := by
  rw [Real.log_mul (by positivity) hF1.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul hA0.ne' ha.ne', Real.log_exp, Real.log_mul hA0.ne' hF0.ne',
    Real.log_div hF1.ne' hF0.ne']
  ring

/-- HM, (1.36) ⇒ (1.37)–(1.38), pp. 35–36: from `u₁ = Λ_t`, `u₂ = Λ_tF₂A_t` and
`Λ_t = βΛ_{t+1}(1 − δ + F₁′)` (with `u₁ > 0`), `u₂/u₁ = A_tF₂` (1.37) and
`u₁(t)/u₁(t+1) = β(1 − δ + F₁′)` (1.38). -/
theorem eq_1_37_1_38 {u1 u2 u1' Λ Λ' F2 F1' A β δ : ℝ} (hu1 : 0 < u1) (hu1' : 0 < u1')
    (h36a : 0 = u1 - Λ) (h36b : 0 = -u2 + Λ * F2 * A) (h36a' : 0 = u1' - Λ')
    (h36c : 0 = -Λ + β * Λ' * (1 - δ + F1')) :
    u2 / u1 = A * F2 ∧ u1 / u1' = β * (1 - δ + F1') := by
  refine ⟨?_, ?_⟩
  · rw [div_eq_iff hu1.ne']; have : Λ = u1 := by linarith
    rw [this] at h36b; linarith
  · rw [div_eq_iff hu1'.ne']; have : Λ' = u1' := by linarith
    rw [this] at h36c; linarith

/-- HM, p. 36: **`F₁` is homogeneous of degree zero.** If `F` has constant returns and the
partial derivative of `F` in its first argument is `d₁` at `(K, AL)` and `d₂` at `(K/A, L)`, then
`d₁ = d₂`: `F₁(K, AL) = F₁(K/A, L)`. -/
theorem gr_F1_hom0 {F : ℝ → ℝ → ℝ} (hF : ∀ l x y : ℝ, 0 < l → F (l * x) (l * y) = l * F x y)
    {A K L d₁ d₂ : ℝ} (hA : 0 < A) (h1 : HasDerivAt (fun k => F k (A * L)) d₁ K)
    (h2 : HasDerivAt (fun k => F k L) d₂ (K / A)) : d₁ = d₂ := by
  have heq : (fun k => F k (A * L)) = fun k => A * F (k / A) L := by
    funext k; rw [← hF A (k / A) L hA, mul_div_cancel₀ k hA.ne']
  have hk : HasDerivAt (fun k => k / A) (1 / A) K := by
    simpa using (hasDerivAt_id K).div_const A
  have h3 := (h2.comp K hk).const_mul A
  rw [heq] at h1
  have := h1.unique h3
  rw [this]; field_simp

/-- HM, pp. 38, 44: **`F₂` is homogeneous of degree zero.** If `F` has constant returns and
the partial derivative of `F` in its second argument is `d₁` at `(K, AL)` and `d₂` at
`(K/A, L)`, then `d₁ = d₂`: `F₂(K, AL) = F₂(K/A, L)`. -/
theorem gr_F2_hom0 {F : ℝ → ℝ → ℝ} (hF : ∀ l x y : ℝ, 0 < l → F (l * x) (l * y) = l * F x y)
    {A K L d₁ d₂ : ℝ} (hA : 0 < A) (h1 : HasDerivAt (fun n => F K n) d₁ (A * L))
    (h2 : HasDerivAt (fun n => F (K / A) n) d₂ L) : d₁ = d₂ := by
  have heq : (fun n => F K n) = fun n => A * F (K / A) (n / A) := by
    funext n; rw [← hF A (K / A) (n / A) hA, mul_div_cancel₀ K hA.ne', mul_div_cancel₀ n hA.ne']
  have hn : HasDerivAt (fun n => n / A) (1 / A) (A * L) := by
    simpa using (hasDerivAt_id (A * L)).div_const A
  have h2' : HasDerivAt (fun n => F (K / A) n) d₂ ((A * L) / A) := by
    rwa [mul_div_cancel_left₀ L hA.ne']
  have h3 := (h2'.comp (A * L) hn).const_mul A
  rw [heq] at h1
  have := h1.unique h3
  rw [this]; field_simp

/-- HM, p. 36 and Appendix A.2, p. 70: the growth factor of capital from the resource
constraint, `g_K = K_{t+1}/K_t = Y_t/K_t − C_t/K_t + 1 − δ = (S_t/Y_t)(Y_t/K_t) + 1 − δ`,
with savings `S_t = Y_t − C_t`. -/
theorem gr_gK {Y C K δ : ℝ} (hK : 0 < K) (hY : 0 < Y) :
    (Y - C + (1 - δ) * K) / K = Y / K - C / K + (1 - δ) ∧
      (Y - C + (1 - δ) * K) / K = (Y - C) / Y * (Y / K) + (1 - δ) := by
  constructor <;> field_simp

/-- HM, (1.40), p. 37: **the trend in hours.** For `a > 0`: `l_t = A_t^ψL_t` is
constant (`g_l = a^ψg_L = 1`) iff `g_L = a^{−ψ}`; then output grows by `g_Y = ag_L = a^{1−ψ}`,
and with `g_C = g_Y` the variable `h = C^{ψ/(1−ψ)}L` is constant: `g_C^{ψ/(1−ψ)}g_L = 1`
(`ψ ≠ 1`). -/
theorem eq_1_40 {a ψ gL : ℝ} (ha : 0 < a) (hψ : ψ ≠ 1) :
    (a ^ ψ * gL = 1 ↔ gL = a ^ (-ψ)) ∧
      (gL = a ^ (-ψ) → a * gL = a ^ (1 - ψ) ∧ (a * gL) ^ (ψ / (1 - ψ)) * gL = 1) := by
  have hpos : 0 < a ^ ψ := Real.rpow_pos_of_pos ha ψ
  have hinv : a ^ (-ψ) = (a ^ ψ)⁻¹ := Real.rpow_neg ha.le ψ
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · rw [hinv]; field_simp; linarith
  · rw [h, hinv]; field_simp
  · have hY : a * gL = a ^ (1 - ψ) := by
      rw [h, Real.rpow_sub ha, Real.rpow_one, Real.rpow_neg ha.le]; field_simp
    refine ⟨hY, ?_⟩
    have h1ψ : (1 : ℝ) - ψ ≠ 0 := sub_ne_zero.2 (Ne.symm hψ)
    rw [hY, ← Real.rpow_mul ha.le, mul_div_cancel₀ ψ h1ψ, h, ← Real.rpow_add ha, add_neg_cancel,
      Real.rpow_zero]

/-- The Boppart–Krusell utility `u(C, L) = (Cv(h))^{1−η}/(1 − η)`, `h = C^{φ}L` with
`φ = ψ/(1 − ψ)` (HM, (1.41), p. 38). -/
noncomputable def bkU (η φ : ℝ) (v : ℝ → ℝ) (C L : ℝ) : ℝ :=
  (C * v (C ^ φ * L)) ^ (1 - η) / (1 - η)

/-- HM, (1.41), p. 38: **the partial derivatives of the Boppart–Krusell utility.** For `C > 0`,
`v(h) > 0` and `v′(h) = d` at `h = C^φL`: `u_C = (Cv)^{−η}(v + φhd)` and
`u_L = (Cv)^{−η}C^{1+φ}d`. -/
theorem bk_partials {η φ C L d : ℝ} {v : ℝ → ℝ} (hη : η ≠ 1) (hC : 0 < C)
    (hv : 0 < v (C ^ φ * L)) (hd : HasDerivAt v d (C ^ φ * L)) :
    HasDerivAt (fun x => bkU η φ v x L)
      ((C * v (C ^ φ * L)) ^ (-η) * (v (C ^ φ * L) + φ * (C ^ φ * L) * d)) C ∧
    HasDerivAt (fun y => bkU η φ v C y) ((C * v (C ^ φ * L)) ^ (-η) * (C ^ (1 + φ) * d)) L := by
  have hx : (1 : ℝ) - η ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have hX : 0 < C * v (C ^ φ * L) := mul_pos hC hv
  have hneg : (C * v (C ^ φ * L)) ^ (1 - η - 1) = (C * v (C ^ φ * L)) ^ (-η) := by ring_nf
  unfold bkU
  constructor
  · have hh : HasDerivAt (fun x => x ^ φ * L) (φ * C ^ (φ - 1) * L) C :=
      (Real.hasDerivAt_rpow_const (Or.inl hC.ne')).mul_const L
    have hin : HasDerivAt (fun x => x * v (x ^ φ * L))
        (1 * v (C ^ φ * L) + C * (d * (φ * C ^ (φ - 1) * L))) C :=
      (hasDerivAt_id C).mul (hd.comp C hh)
    have := (hin.rpow_const (p := 1 - η) (Or.inl hX.ne')).div_const (1 - η)
    convert this using 1
    rw [hneg, Real.rpow_sub_one hC.ne']
    field_simp
  · have hh : HasDerivAt (fun y => C ^ φ * y) (C ^ φ * 1) L := (hasDerivAt_id L).const_mul _
    have hin : HasDerivAt (fun y => C * v (C ^ φ * y)) (C * (d * (C ^ φ * 1))) L :=
      (hd.comp L hh).const_mul C
    have := (hin.rpow_const (p := 1 - η) (Or.inl hX.ne')).div_const (1 - η)
    convert this using 1
    rw [hneg, Real.rpow_add hC, Real.rpow_one]
    field_simp

/-- HM, (1.41), p. 38: **Boppart–Krusell preferences are consistent with a trend in hours.**
Scale consumption by `g > 0` and hours by `g^{−φ}`, so that `h = C^φL` is unchanged. Then the
marginal utility of consumption is multiplied by `g^{−η}` (so the intertemporal MRS is constant,
requirement 2) and the marginal disutility of hours by `g^{−η}g^{1+φ}` (so the intratemporal
MRS grows by `g^{1+φ} = g^{1/(1−ψ)}`, requirement 1). -/
theorem eq_1_41_if {η φ C L g d : ℝ} {v : ℝ → ℝ} (hC : 0 < C) (hg : 0 < g)
    (hv : 0 < v (C ^ φ * L)) :
    (g * C) ^ φ * (g ^ (-φ) * L) = C ^ φ * L ∧
      (g * C * v ((g * C) ^ φ * (g ^ (-φ) * L))) ^ (-η) *
          (v ((g * C) ^ φ * (g ^ (-φ) * L)) + φ * ((g * C) ^ φ * (g ^ (-φ) * L)) * d) =
        g ^ (-η) * ((C * v (C ^ φ * L)) ^ (-η) * (v (C ^ φ * L) + φ * (C ^ φ * L) * d)) ∧
      (g * C * v ((g * C) ^ φ * (g ^ (-φ) * L))) ^ (-η) * ((g * C) ^ (1 + φ) * d) =
        g ^ (-η) * g ^ (1 + φ) * ((C * v (C ^ φ * L)) ^ (-η) * (C ^ (1 + φ) * d)) := by
  have hh : (g * C) ^ φ * (g ^ (-φ) * L) = C ^ φ * L := by
    rw [Real.mul_rpow hg.le hC.le, Real.rpow_neg hg.le]
    have : g ^ φ ≠ 0 := (Real.rpow_pos_of_pos hg _).ne'
    field_simp
  have hX : 0 ≤ C * v (C ^ φ * L) := (mul_pos hC hv).le
  refine ⟨hh, ?_, ?_⟩
  · rw [hh, mul_assoc, Real.mul_rpow hg.le hX]; ring
  · rw [hh, mul_assoc, Real.mul_rpow hg.le hX, Real.mul_rpow hg.le hC.le]; ring

/-- HM, (1.42), p. 38: with (1.39) `u = C^{1−η}v(1 − L)/(1 − η)`, `u₁ = C^{−η}v`,
`u₂ = C^{1−η}v′/(1 − η)`, the static condition (1.37) `u₂/u₁ = A F₂(K, AL)` with
`F₂(K, AL) = F₂(K/A, L)` becomes `v′/((1 − η)v) · C/A = F₂(K/A, L)`. -/
theorem eq_1_42 {η C A v v' F2 : ℝ} (hη : η ≠ 1) (hC : 0 < C) (hA : 0 < A) (hv : v ≠ 0) :
    C ^ (1 - η) * v' / (1 - η) / (C ^ (-η) * v) = A * F2 ↔
      v' / ((1 - η) * v) * (C / A) = F2 := by
  have hx : (1 : ℝ) - η ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have hc : C ^ (1 - η) = C * C ^ (-η) := by
    rw [sub_eq_add_neg, Real.rpow_add hC, Real.rpow_one]
  have hp : C ^ (-η) ≠ 0 := (Real.rpow_pos_of_pos hC _).ne'
  rw [hc]
  constructor <;> intro h
  · field_simp at h ⊢; linarith
  · field_simp at h ⊢; linarith

/-- HM, (1.43), p. 38: the intertemporal condition in stationary variables. With
`A_{t+1} = aA_t`,
`C_t^{−η}v_t/(C_{t+1}^{−η}v_{t+1}) = a^η(C_t/A_t)^{−η}v_t/((C_{t+1}/A_{t+1})^{−η}v_{t+1})`. -/
theorem eq_1_43 {η a At Ct Ct1 vt vt1 : ℝ} (ha : 0 < a) (hAt : 0 < At) (hCt : 0 < Ct)
    (hCt1 : 0 < Ct1) :
    Ct ^ (-η) * vt / (Ct1 ^ (-η) * vt1) =
      a ^ η * (Ct / At) ^ (-η) * vt / ((Ct1 / (a * At)) ^ (-η) * vt1) := by
  rw [Real.div_rpow hCt.le hAt.le, Real.div_rpow hCt1.le (by positivity),
    Real.mul_rpow ha.le hAt.le, Real.rpow_neg ha.le, Real.rpow_neg hAt.le]
  have h1 : a ^ η ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have h2 : At ^ η ≠ 0 := (Real.rpow_pos_of_pos hAt _).ne'
  have h3 : Ct1 ^ (-η) ≠ 0 := (Real.rpow_pos_of_pos hCt1 _).ne'
  rcases eq_or_ne vt1 0 with h | h
  · simp [h]
  field_simp

/-- HM, (1.44), p. 38: with constant returns, `K_{t+1} = F(K_t, A_tL_t) + (1 − δ)K_t − C_t` and
`A_{t+1} = aA_t` give `K_{t+1}/(A_{t+1}/a) = F(K_t/A_t, L_t) + (1 − δ)K_t/A_t − C_t/A_t`. -/
theorem eq_1_44 {F : ℝ → ℝ → ℝ} (hF : ∀ l x y : ℝ, 0 < l → F (l * x) (l * y) = l * F x y)
    {a At Kt Lt Ct δ : ℝ} (ha : 0 < a) (hAt : 0 < At) :
    (F Kt (At * Lt) + (1 - δ) * Kt - Ct) / (a * At / a) =
      F (Kt / At) Lt + (1 - δ) * (Kt / At) - Ct / At := by
  have h := hF At (Kt / At) Lt hAt
  rw [mul_div_cancel₀ Kt hAt.ne'] at h
  rw [h, mul_div_cancel_left₀ At ha.ne']
  field_simp

/-- HM, p. 39: **the stationary resource constraint.** In a steady state of (1.44)
(`ak = F(k, L) + (1 − δ)k − c`), `0 = F(k, L) + (1 − δ − a)k − c`. -/
theorem gr_steady_resource {Fk k c a δ : ℝ} (h : a * k = Fk + (1 - δ) * k - c) :
    0 = Fk + (1 - δ - a) * k - c := by linarith

/-- HM, p. 39: **the printed stationary resource constraint is wrong.** The book prints
`0 = F(k, L) − (1 − δ − a)k − c`. At a steady state of (1.44) this holds only if
`(1 − δ − a)k = 0`; e.g. with `a = 1.003`, `δ = 0.014` (Table 1.1) and `k > 0` it fails. -/
theorem gr_steady_resource_printed_false {Fk k c a δ : ℝ} (h : a * k = Fk + (1 - δ) * k - c) :
    (0 = Fk - (1 - δ - a) * k - c ↔ (1 - δ - a) * k = 0) ∧
      (a = 1.003 → δ = 0.014 → 0 < k → ¬ 0 = Fk - (1 - δ - a) * k - c) := by
  refine ⟨⟨fun h' => by linarith, fun h' => by linarith⟩, fun ha hδ hk h' => ?_⟩
  subst ha hδ
  have : (1 - 0.014 - 1.003 : ℝ) * k = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · norm_num at h1
  · exact hk.ne' h1

/-- HM, p. 39: **the detrended problem.** With `u(C, 1 − L) = C^{1−η}v(1 − L)/(1 − η)`,
`C_s = A_sc_s`, `A_s = A₀aˢ` (`A₀, a > 0`, `c_s ≥ 0`):
`βˢu(C_s, 1 − L_s) = A₀^{1−η}β̃ˢ c_s^{1−η}v(1 − L_s)/(1 − η)` with `β̃ = βa^{1−η}`; and the
resource constraint `C_s ≤ F(K_s, A_sL_s) + (1 − δ)K_s − K_{s+1}` is equivalent to
`c_s ≤ F(k_s, L_s) + (1 − δ)k_s − ak_{s+1}` with `k_s = K_s/A_s`. -/
theorem gr_detrended {F : ℝ → ℝ → ℝ} (hF : ∀ l x y : ℝ, 0 < l → F (l * x) (l * y) = l * F x y)
    {η β a A0 cs vs ks ks1 Ls δ : ℝ} (s : ℕ) (ha : 0 < a) (hA0 : 0 < A0) (hc : 0 ≤ cs) :
    β ^ s * ((A0 * a ^ s * cs) ^ (1 - η) * vs / (1 - η)) =
        A0 ^ (1 - η) * ((β * a ^ (1 - η)) ^ s * (cs ^ (1 - η) * vs / (1 - η))) ∧
      (A0 * a ^ s * cs ≤ F (A0 * a ^ s * ks) (A0 * a ^ s * Ls) + (1 - δ) * (A0 * a ^ s * ks) -
          A0 * a ^ (s + 1) * ks1 ↔ cs ≤ F ks Ls + (1 - δ) * ks - a * ks1) := by
  have hAs : 0 < A0 * a ^ s := mul_pos hA0 (pow_pos ha s)
  refine ⟨?_, ?_⟩
  · rw [Real.mul_rpow hAs.le hc, Real.mul_rpow hA0.le (pow_pos ha s).le, mul_pow,
      ← Real.rpow_natCast (a ^ (1 - η)) s, ← Real.rpow_mul ha.le,
      ← Real.rpow_natCast a s, ← Real.rpow_mul ha.le, mul_comm (1 - η) (s : ℝ)]
    ring
  · rw [hF _ ks Ls hAs, pow_succ]
    constructor <;> intro h
    · have : A0 * a ^ s * cs ≤ A0 * a ^ s * (F ks Ls + (1 - δ) * ks - a * ks1) := by
        linarith
      exact le_of_mul_le_mul_left this hAs
    · nlinarith [mul_le_mul_of_nonneg_left h hAs.le]

/-- HM, p. 39: **the printed detrended objective is wrong for `η > 1`.** Dropping `1/(1 − η)`
from `c^{1−η}v/(1 − η)` reverses preferences when `η > 1`: with `η = 2`, `v = 1`, the book's
objective `c^{1−η}v` ranks `c = 1` above `c = 2`, while utility ranks `c = 2` above `c = 1`. -/
theorem gr_detrended_printed_false :
    (2 : ℝ) ^ (1 - (2 : ℝ)) * 1 < (1 : ℝ) ^ (1 - (2 : ℝ)) * 1 ∧
      (1 : ℝ) ^ (1 - (2 : ℝ)) * 1 / (1 - 2) < (2 : ℝ) ^ (1 - (2 : ℝ)) * 1 / (1 - 2) := by
  norm_num

end HM.BasicModels
