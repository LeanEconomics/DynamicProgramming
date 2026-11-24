/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMBasicModels.Benchmark

/-!
# End-of-chapter Problems

HM, Chapter 1, Problems 1.1–1.7, pp. 75–77. All seven have analytic content.

* **Problem 1.1**: the finite-horizon Ramsey problem (1.3) meets the assumptions of
  Theorem 1.2.1: its constraint functions are concave (`problem_1_1_concave`) and, if `K_t > 0`
  and `f > 0` on `(0, ∞)`, a Slater point exists (`problem_1_1_slater`).
* **Problem 1.2**: Swanson's risk aversion for (1.49d) and the consumption-only coefficient for
  (1.49c) (`problem_1_2_1`, `problem_1_2_2`, from `sep_swanson`, `ghh_swanson`).
* **Problem 1.3** (Hercowitz–Sampson): the Euler equation from the first-order conditions
  (`problem_1_3_1`); investment and consumption from `K′ = k₀K^{k₁}` (`problem_1_3_2`); the
  constant-savings guess satisfies the Euler equation iff `s = αβδ/(1 − β(1 − δ))`, i.e.
  `k₀ = (αβδ/(1 − β(1 − δ)))^δ` (`problem_1_3_4`); see also `hs_bellman`, `hs_policy`.
* **Problem 1.4** (two vintages): `K₁′ = sY` solves the problem iff
  `s^η = βa + β²(1 − a)δ^{1−η}` (`problem_1_4`, from `br_bellman`). The problem prints
  `1 − s = [βa + β²(1 − a)δ^{1−η}]^{1/η}`, which is false (`problem_1_4_printed_false`).
* **Problem 1.5**: stochastic dynamic programming gives (1.27) (`problem_1_5`, from
  `sto_envelope` and `sto_euler_from_dp`).
* **Problem 1.6** (benchmark with `η = 1`, `δ = 1`): `k_{t+1} = (αβ/a)Z_tk_t^αL_t^{1−α}` and
  constant hours `L = (1 − α)/(1 − α + θ(1 − αβ))` (`problem_1_6`).
* **Problem 1.7** (adjustment costs with flexible hours): the coefficients of the log-linear
  guesses (`problem_1_7`).
-/

namespace HM.BasicModels

open Filter Topology

/-- HM, Problem 1.1, p. 75: **the constraint functions of (1.3) are concave.** For decision
vectors `x = (C, K)` (sequences), the resource constraint
`h_s(x) = f(K_s) − C_s − K_{s+1}` is concave on `{x | K ≥ 0}` when `f` is concave on `[0, ∞)`;
the nonnegativity constraints `C_s ≥ 0`, `K_{s+1} ≥ 0` are linear. -/
theorem problem_1_1_concave {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f) (s : ℕ) :
    ConcaveOn ℝ {x : (ℕ → ℝ) × (ℕ → ℝ) | ∀ n, 0 ≤ x.2 n}
      (fun x => f (x.2 s) - x.1 s - x.2 (s + 1)) := by
  refine ⟨fun x hx y hy a b ha hb hab n => ?_, fun x hx y hy a b ha hb hab => ?_⟩
  · simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx n)) (mul_nonneg hb (hy n))
  · have h := hf.2 (Set.mem_Ici.2 (hx s)) (Set.mem_Ici.2 (hy s)) ha hb hab
    simp only [smul_eq_mul] at h
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    nlinarith

/-- HM, Problem 1.1, p. 75: **the Slater condition holds for (1.3).** If `K_t = k₀ > 0` and
`f > 0` on `(0, ∞)`, the plan `K_{s+1} = f(K_s)/3`, `C_s = f(K_s)/3` satisfies every constraint
strictly: `C_s > 0`, `K_{s+1} > 0` and `C_s + K_{s+1} < f(K_s)`. -/
theorem problem_1_1_slater {f : ℝ → ℝ} {k0 : ℝ} (hk0 : 0 < k0) (hf : ∀ k, 0 < k → 0 < f k) :
    ∃ C K : ℕ → ℝ, K 0 = k0 ∧ ∀ s, 0 < C s ∧ 0 < K (s + 1) ∧ K (s + 1) + C s < f (K s) := by
  let K : ℕ → ℝ := fun n => Nat.rec k0 (fun _ x => f x / 3) n
  have hK : ∀ n, K (n + 1) = f (K n) / 3 := fun n => rfl
  have hpos : ∀ n, 0 < K n := fun n => by
    induction n with
    | zero => exact hk0
    | succ n ih => rw [hK]; exact div_pos (hf _ ih) (by norm_num)
  refine ⟨fun s => f (K s) / 3, K, rfl, fun s => ⟨div_pos (hf _ (hpos s)) (by norm_num),
    hpos (s + 1), ?_⟩⟩
  rw [hK]
  linarith [hf _ (hpos s)]

/-- HM, Problem 1.2, part 1, p. 75: Swanson's coefficient of relative risk aversion (1.51) for
the separable utility (1.49d) is `R(C, L) = ηγ₁(1 + s)/(γ₁ + ηs)`,
`s = γ₀(1 − L)^{1−γ₁}C^{η−1}` (from `sep_swanson`). -/
theorem problem_1_2_1 {η γ₀ γ₁ C L : ℝ} (hη : 0 < η) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁) (hC : 0 < C)
    (hL1 : L < 1) :
    let u1 := C ^ (-η)
    let u2 := -(γ₀ * (1 - L) ^ (-γ₁))
    let u11 := -η * C ^ (-η - 1)
    let u22 := -(γ₀ * γ₁ * (1 - L) ^ (-γ₁ - 1))
    let w := -u2 / u1
    let lam := (u1 * 0 - u2 * u11) / (u1 * u22 - u2 * 0)
    let s := γ₀ * (1 - L) ^ (1 - γ₁) * C ^ (η - 1)
    (-u11 + lam * 0) / u1 * ((C + w * (1 - L)) / (1 + w * lam)) =
      η * γ₁ * (1 + s) / (γ₁ + η * s) := by
  intro u1 u2 u11 u22 w lam s
  have h := sep_swanson hη hγ₀ hγ₁ hC hL1
  simp only at h
  obtain ⟨-, hs, hR⟩ := h
  simp only [u1, u2, u11, u22, w, lam, s]
  rw [← hs]
  exact hR

/-- HM, Problem 1.2, part 2, p. 75: Swanson's consumption-only coefficient of relative risk
aversion for the GHH utility (1.49c) is `ηC/(C − ν₀L^{1+ν₁}/(1 + ν₁))`, since `λ = 0`
(from `ghh_swanson`). -/
theorem problem_1_2_2 {η ν₀ ν₁ L C : ℝ} (hX : 0 < C - ν₀ / (1 + ν₁) * L ^ (1 + ν₁)) :
    let X := C - ν₀ / (1 + ν₁) * L ^ (1 + ν₁)
    let u1 := X ^ (-η)
    let u2 := -(ν₀ * L ^ ν₁ * X ^ (-η))
    let u11 := -η * X ^ (-η - 1)
    let u12 := η * ν₀ * L ^ ν₁ * X ^ (-η - 1)
    let u22 := -(ν₀ * ν₁ * L ^ (ν₁ - 1) * X ^ (-η)) - η * ν₀ ^ 2 * L ^ (2 * ν₁) * X ^ (-η - 1)
    let lam := (u1 * u12 - u2 * u11) / (u1 * u22 - u2 * u12)
    (-u11 + lam * u12) / u1 * (C / (1 + (-u2 / u1) * lam)) = η * C / X := by
  intro X u1 u2 u11 u12 u22 lam
  exact (ghh_swanson (η := η) (ν₀ := ν₀) (ν₁ := ν₁) (L := L) (C := C) hX).2

/-- HM, Problem 1.3, part 1, p. 75: **the Euler equation of the Hercowitz–Sampson model.** If the
first-order conditions for `C_t` and `K_{t+1}` hold,
`1/C_t = Λ_tδK_{t+1}/I_t` (at `t` and `t + 1`) and
`Λ_t = βΛ_{t+1}K_{t+2}((1 − δ)/K_{t+1} + αδK_{t+1}^{α−1}/I_{t+1})` (the partial derivatives of
`K^{1−δ}(K^α − C)^δ`, `hs_partials`), then
`I_t/C_t = β((1 − δ)I_{t+1} + αδK_{t+1}^α)/C_{t+1}`. -/
theorem problem_1_3_1 {α β δ Ct Ct1 It It1 Kt1 Kt2 Λt Λt1 : ℝ} (hδ : 0 < δ) (hCt : 0 < Ct)
    (hCt1 : 0 < Ct1) (hIt : 0 < It) (hIt1 : 0 < It1) (hK1 : 0 < Kt1) (hK2 : 0 < Kt2)
    (hfoc : 1 / Ct = Λt * δ * Kt1 / It) (hfoc' : 1 / Ct1 = Λt1 * δ * Kt2 / It1)
    (heul : Λt = β * Λt1 * Kt2 * ((1 - δ) / Kt1 + α * δ * Kt1 ^ (α - 1) / It1)) :
    It / Ct = β * ((1 - δ) * It1 + α * δ * Kt1 ^ α) / Ct1 := by
  have hΛ : Λt = It / (δ * Ct * Kt1) := by field_simp at hfoc ⊢; linarith
  have hΛ' : Λt1 = It1 / (δ * Ct1 * Kt2) := by field_simp at hfoc' ⊢; linarith
  rw [hΛ, hΛ', Real.rpow_sub_one hK1.ne'] at heul
  field_simp at heul ⊢
  linear_combination heul

/-- HM, Problem 1.3, part 2, p. 75: if `K_{t+1} = K_t^{1−δ}I_t^δ = k₀K_t^{k₁}` with
`k₁ = 1 − δ + αδ`, then investment is `I_t = k₀^{1/δ}K_t^α` and consumption
`C_t = (1 − k₀^{1/δ})K_t^α`. -/
theorem problem_1_3_2 {α δ k0 K I : ℝ} (hδ : 0 < δ) (hK : 0 < K) (hI : 0 < I) (hk0 : 0 < k0)
    (hpol : K ^ (1 - δ) * I ^ δ = k0 * K ^ (1 - δ + α * δ)) :
    I = k0 ^ (1 / δ) * K ^ α ∧ K ^ α - I = (1 - k0 ^ (1 / δ)) * K ^ α := by
  have hKd : 0 < K ^ (1 - δ) := Real.rpow_pos_of_pos hK _
  have h1 : I ^ δ = k0 * K ^ (α * δ) := by
    apply mul_left_cancel₀ hKd.ne'
    rw [hpol, Real.rpow_add hK]; ring
  have h2 : I = (I ^ δ) ^ (1 / δ) := by
    rw [← Real.rpow_mul hI.le, mul_one_div_cancel hδ.ne', Real.rpow_one]
  have hI' : I = k0 ^ (1 / δ) * K ^ α := by
    rw [h2, h1, Real.mul_rpow hk0.le (Real.rpow_nonneg hK.le _), ← Real.rpow_mul hK.le,
      mul_assoc, mul_one_div_cancel hδ.ne', mul_one]
  exact ⟨hI', by rw [hI']; ring⟩

/-- HM, Problem 1.3, parts 3–4, p. 76: with the constant-savings guess `I = sY`, `C = (1 − s)Y`
(`c₀ = 1 − s`, `c₁ = α`), the Euler equation of `problem_1_3_1`,
`s/(1 − s) = β((1 − δ)s + αδ)/(1 − s)`, holds iff `s = αβδ/(1 − β(1 − δ))`; then
`k₀ = s^δ = (αβδ/(1 − β(1 − δ)))^δ` and `k₁ = 1 − δ + αδ` (`hs_policy`). -/
theorem problem_1_3_4 {α β δ s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hδ0 : 0 < δ)
    (hs1 : s < 1) :
    s / (1 - s) = β * ((1 - δ) * s + α * δ) / (1 - s) ↔ s = α * β * δ / (1 - β * (1 - δ)) := by
  have h1s : (1 : ℝ) - s ≠ 0 := by linarith
  have hE : (1 : ℝ) - β * (1 - δ) ≠ 0 := by nlinarith
  rw [div_left_inj' h1s, eq_div_iff hE]
  constructor <;> intro h <;> linarith

/-- HM, Problem 1.4, p. 76: **the vintage model is solved by `K₁′ = sY`** with
`s^η = βa + β²(1 − a)δ^{1−η}`: `V(K₁, K₂) = (PK₁^{1−η} + QK₂^{1−η})/(1 − η)` with
`Q = (1 − s)^{−η}(1 − a)`, `P = (1 − s)^{−η}a + βQδ^{1−η}` solves the Bellman equation with
the maximum at `K₁′ = sY` (`br_bellman` with `a₁ = a`, `a₂ = 1 − a`, no labour term). -/
theorem problem_1_4 {η β δ a s K₁ K₂ : ℝ} (hη0 : 0 < η) (hη1 : η ≠ 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hδ : 0 < δ) (hs0 : 0 < s) (hs1 : s < 1)
    (hsη : s ^ η = β * a + β ^ 2 * (1 - a) * δ ^ (1 - η)) (hK₁ : 0 < K₁)
    (hX : 0 < a * K₁ ^ (1 - η) + (1 - a) * K₂ ^ (1 - η) + 0) :
    let Y := (a * K₁ ^ (1 - η) + (1 - a) * K₂ ^ (1 - η) + 0) ^ (1 / (1 - η))
    let Q := (1 - s) ^ (-η) * (1 - a)
    let P := (1 - s) ^ (-η) * a + β * Q * δ ^ (1 - η)
    let R := (1 - s) ^ (-η) * 0 / (1 - β)
    let V := fun k₁ k₂ : ℝ => (P * k₁ ^ (1 - η) + Q * k₂ ^ (1 - η) + R) / (1 - η)
    (∀ k ∈ Set.Ioo 0 Y, (Y - k) ^ (1 - η) / (1 - η) + β * V k (δ * K₁) ≤ V K₁ K₂) ∧
      (Y - s * Y) ^ (1 - η) / (1 - η) + β * V (s * Y) (δ * K₁) = V K₁ K₂ :=
  br_bellman hη0 hη1 hβ0 hβ1 hδ hs0 hs1 hsη hK₁ hX

/-- HM, Problem 1.4, p. 76: **the printed savings rate is wrong.** The problem prints
`1 − s = [βa + β²(1 − a)δ^{1−η}]^{1/η}`. At `η = 2`, `β = 1/6`, `a = δ = 1/2` the right-hand
side is `1/3`, so the printed formula gives `s = 2/3`, but `(2/3)^2 ≠ 1/9 = βa + β²(1 − a)δ^{−1}`,
while the correct `s = 1/3` satisfies `s^η = βa + β²(1 − a)δ^{1−η}`. -/
theorem problem_1_4_printed_false :
    (1 / 6 : ℝ) * (1 / 2) + (1 / 6) ^ 2 * (1 - 1 / 2) * (1 / 2) ^ (1 - (2 : ℝ)) = 1 / 9 ∧
      ((1 / 9 : ℝ)) ^ (1 / (2 : ℝ)) = 1 / 3 ∧ (1 / 3 : ℝ) ^ (2 : ℝ) = 1 / 9 ∧
      (1 - 1 / 3 : ℝ) ^ (2 : ℝ) ≠ 1 / 9 := by
  have h2 : (1 / 2 : ℝ) ^ (1 - (2 : ℝ)) = 2 := by
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; norm_num
  have h3 : ((1 / 9 : ℝ)) ^ (1 / (2 : ℝ)) = 1 / 3 := by
    rw [show (1 / 9 : ℝ) = (1 / 3) ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  refine ⟨by rw [h2]; norm_num, h3, by rw [Real.rpow_two]; norm_num, ?_⟩
  rw [Real.rpow_two]; norm_num

/-- HM, Problem 1.5, p. 76: **the stochastic Euler equation (1.27) from dynamic programming.**
With the envelope condition `v_j′(K′) = u′(C_{t+1,j})(z_jf′(K′) + 1 − δ)` in every state
(`sto_envelope`) and the first-order condition `u′(C_t) = β∑_j P_{ij}v_j′(K′)` of the Bellman
equation, `1 = β∑_j P_{ij} u′(C_{t+1,j})/u′(C_t) (1 − δ + z_jf′(K′))` (`sto_euler_from_dp`). -/
theorem problem_1_5 {ι : Type*} [Fintype ι] {β δ u'Ct f'K : ℝ} {P z u'C1 v' : ι → ℝ}
    (hpos : 0 < u'Ct) (hfoc : u'Ct = β * ∑ j, P j * v' j)
    (henv : ∀ j, v' j = u'C1 j * (z j * f'K + 1 - δ)) :
    1 = β * ∑ j, P j * (u'C1 j / u'Ct * (1 - δ + z j * f'K)) :=
  sto_euler_from_dp hpos hfoc henv

/-- HM, Problem 1.6, p. 77: **the benchmark model with `η = 1`, `δ = 1`.** With
`u = ln C + θ ln(1 − L)` the scaled conditions are `λ = 1/c`, `θc = w(1 − L)`,
`w = (1 − α)y/L`, `λ_t = (β/a)E_tλ_{t+1}αy_{t+1}/k_{t+1}`, `ak_{t+1} = y_t − c_t`. With the guess
`ak_{t+1} = sy_t`, `c = (1 − s)y` (so `y_{t+1}/c_{t+1} = 1/(1 − s)` in every state), the Euler
equation holds iff `s = αβ`, i.e. `k_{t+1} = (αβ/a)Z_tk_t^αL_t^{1−α}`; and the labour condition
holds iff hours are the constant `L = (1 − α)/(1 − α + θ(1 − αβ))`. -/
theorem problem_1_6 {α β θ a y k' L s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hθ : 0 < θ) (ha : 0 < a) (hy : 0 < y) (hs1 : s < 1) (hk' : a * k' = s * y)
    (hk'0 : 0 < k') (hL0 : 0 < L) :
    (1 / ((1 - s) * y) = β / a * (α / ((1 - s) * k')) ↔ s = α * β) ∧
      (s = α * β → (θ * ((1 - s) * y) = (1 - α) * y / L * (1 - L) ↔
        L = (1 - α) / (1 - α + θ * (1 - α * β)))) := by
  have h1s : 0 < 1 - s := by linarith
  refine ⟨?_, fun hs => ?_⟩
  · rw [show β / a * (α / ((1 - s) * k')) = α * β / (a * (1 - s) * k') by
      field_simp, div_eq_div_iff (by positivity) (by positivity)]
    constructor <;> intro h
    · have h2 : (1 - s) * (a * k' - α * β * y) = 0 := by linear_combination h
      have h3 : a * k' - α * β * y = 0 := by
        rcases mul_eq_zero.1 h2 with h4 | h4
        · exact absurd h4 h1s.ne'
        · exact h4
      have h5 : s * y = α * β * y := by linarith
      exact mul_right_cancel₀ hy.ne' h5
    · subst h
      linear_combination (1 - α * β) * hk'
  · subst hs
    have hd : 0 < 1 - α + θ * (1 - α * β) := by nlinarith
    rw [eq_div_iff hd.ne']
    constructor <;> intro h
    · field_simp at h
      nlinarith
    · have : (1 - α) * y / L * (1 - L) = θ * ((1 - α * β) * y) := by
        field_simp
        nlinarith
      linarith

/-- HM, Problem 1.7, p. 77: **adjustment costs with flexible hours.** With
`u = ln C − θL^{1+ω}/(1 + ω)`, `K′ = K^{1−δ}I^δ` and `Y = ZK^αL^{1−α}`, take
`s = αβδ/(1 − β(1 − δ))`, `I = sY`, `C = (1 − s)Y`. The intratemporal condition
`θL^ω = (1/C)(1 − α)Y/L` holds iff `L = n₁ = ((1 − α)/(θ(1 − s)))^{1/(1+ω)}` (so `n₂ = n₃ = 0`);
then `C = c₁Z^{c₂}K^{c₃}` with `c₁ = (1 − s)n₁^{1−α}`, `c₂ = 1`, `c₃ = α`, and
`K′ = k₁Z^{k₂}K^{k₃}` with `k₁ = s^δn₁^{(1−α)δ}`, `k₂ = δ`, `k₃ = 1 − δ + αδ`; the Euler equation
holds by `problem_1_3_4`. -/
theorem problem_1_7 {α δ θ ω s Z K L : ℝ} (hα1 : α < 1) (hθ : 0 < θ) (hω : 0 < ω)
    (hs0 : 0 < s) (hs1 : s < 1) (hZ : 0 < Z) (hK : 0 < K) (hL : 0 < L) :
    (θ * L ^ ω = 1 / ((1 - s) * (Z * K ^ α * L ^ (1 - α))) *
        ((1 - α) * (Z * K ^ α * L ^ (1 - α)) / L) ↔
      L = ((1 - α) / (θ * (1 - s))) ^ (1 / (1 + ω))) ∧
    (1 - s) * (Z * K ^ α * L ^ (1 - α)) = (1 - s) * L ^ (1 - α) * Z ^ (1 : ℝ) * K ^ α ∧
    K ^ (1 - δ) * (s * (Z * K ^ α * L ^ (1 - α))) ^ δ =
      s ^ δ * (L ^ (1 - α)) ^ δ * Z ^ δ * K ^ (1 - δ + α * δ) := by
  have h1s : 0 < 1 - s := by linarith
  have hY : 0 < Z * K ^ α * L ^ (1 - α) := by positivity
  have hLω : L ^ ω * L = L ^ (1 + ω) := by
    rw [Real.rpow_add hL, Real.rpow_one, mul_comm]
  refine ⟨?_, by rw [Real.rpow_one]; ring, ?_⟩
  · have hiff : θ * L ^ ω = 1 / ((1 - s) * (Z * K ^ α * L ^ (1 - α))) *
        ((1 - α) * (Z * K ^ α * L ^ (1 - α)) / L) ↔ L ^ (1 + ω) = (1 - α) / (θ * (1 - s)) := by
      rw [← hLω]
      field_simp
    rw [hiff]
    have h1ω : (1 : ℝ) + ω ≠ 0 := by linarith
    constructor <;> intro h
    · rw [← h, ← Real.rpow_mul hL.le, mul_one_div_cancel h1ω, Real.rpow_one]
    · rw [h, ← Real.rpow_mul (div_pos (by linarith) (by positivity)).le, one_div_mul_cancel h1ω,
        Real.rpow_one]
  · rw [Real.mul_rpow hs0.le hY.le, Real.mul_rpow (mul_pos hZ (Real.rpow_pos_of_pos hK _)).le
      (Real.rpow_pos_of_pos hL _).le, Real.mul_rpow hZ.le (Real.rpow_pos_of_pos hK _).le,
      ← Real.rpow_mul hK.le, Real.rpow_add hK]
    ring

end HM.BasicModels
