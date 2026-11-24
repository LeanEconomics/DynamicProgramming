/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination

/-!
# The time-to-build model

HM, §4.5, pp. 181–186 (Kydland and Prescott, 1982). New projects `S_{4t}` take four quarters;
the investment outlays are `I_t = Σᵢωᵢ S_{it}` (4.32), the pipeline is `S_{i,t+1} = S_{i+1,t}`
(4.33) and `K_{t+1} = (1 − δ)K_t + S_{1t}` (4.34).

* `eq_4_32_weights`: the Kydland–Prescott (`ωᵢ = 1/4`) and Christiano–Todd
  (`0.01, 0.33, 0.33, 0.33`) weights sum to one.
* `ttb_discount`, `ttb_scaling`: with `A_{t+s} = a^sA_t`, `β^sA_{t+s}^{1−η} = A_t^{1−η}β̃^s`,
  `β̃ = βa^{1−η}`, and the constraints scale by `A_t` (the scaled Lagrangian, p. 182).
* `eq_4_35a`, `eq_4_35b`: the first-order conditions for `c_t` and `L_t` (marginal utility of
  consumption, and `θc/(1 − L)` as the marginal rate of substitution).
* `eq_4_35e`: (4.35c) and (4.35d) imply the Euler equation (4.35e) (stated for realised paths).
* `eq_4_36`: the linear law of motion `x_{t+1} = Ax_t + Bu_t + [0, …, 0, ε]ᵀ` of the LQ problem.
* `eq_4_37`, `ttb_s1`, `ttb_pipeline_ss`, `ttb_ik`, `ttb_kL`, `ttb_L`: the stationary
  solution, `y/k = (a − β̃(1 − δ))/(αβ̃)·(ω₁ + (a/β̃)ω₂ + (a/β̃)²ω₃ + (a/β̃)³ω₄)`,
  `s₁ = (a + δ − 1)k`, `sᵢ = a^{i−1}s₁`, `i/k = (a + δ − 1)Σᵢa^{i−1}ωᵢ`, `k/L = (y/k)^{1/(α−1)}`,
  and hours from the stationary (4.35b).
-/

namespace HM.PerturbationApplications

open Matrix

/-- HM, (4.32), p. 181 and p. 186: the two weight vectors used in the text sum to one. -/
theorem eq_4_32_weights :
    (1 / 4 + 1 / 4 + 1 / 4 + 1 / 4 : ℝ) = 1 ∧ (0.01 + 0.33 + 0.33 + 0.33 : ℝ) = 1 := by
  norm_num

/-- HM, p. 182: with `A_{t+s} = a^sA_t`, `β^sA_{t+s}^{1−η} = A_t^{1−η}(βa^{1−η})^s`. -/
theorem ttb_discount {a A β η : ℝ} (ha : 0 < a) (hA : 0 < A) (s : ℕ) :
    β ^ s * (a ^ s * A) ^ (1 - η) = A ^ (1 - η) * (β * a ^ (1 - η)) ^ s := by
  rw [Real.mul_rpow (pow_pos ha s).le hA.le, mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_natCast (a ^ (1 - η)), ← Real.rpow_mul ha.le, ← Real.rpow_natCast a s,
    ← Real.rpow_mul ha.le, mul_comm (s : ℝ) (1 - η)]
  ring

/-- HM, p. 182: the resource and capital constraints in levels are `A_t` times their scaled
versions: `ZK^α(AL)^{1−α} − C − ΣωᵢSᵢ = A(Zk^αL^{1−α} − c − Σωᵢsᵢ)` and
`K' − (1 − δ)K − S₁ = A(ak' − (1 − δ)k − s₁)` with `K' = aAk'`. -/
theorem ttb_scaling {A Z k L c α δ a k' : ℝ} (hA : 0 < A) (hk : 0 < k) (hL : 0 < L)
    (ω s : Fin 4 → ℝ) :
    Z * (A * k) ^ α * (A * L) ^ (1 - α) - A * c - ∑ i, ω i * (A * s i) =
        A * (Z * k ^ α * L ^ (1 - α) - c - ∑ i, ω i * s i) ∧
      a * A * k' - (1 - δ) * (A * k) - A * s 0 = A * (a * k' - (1 - δ) * k - s 0) := by
  refine ⟨?_, by ring⟩
  rw [Real.mul_rpow hA.le hk.le, Real.mul_rpow hA.le hL.le]
  have : A ^ α * A ^ (1 - α) = A := by
    rw [← Real.rpow_add hA, add_sub_cancel, Real.rpow_one]
  have e : ∑ i, ω i * (A * s i) = A * ∑ i, ω i * s i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  linear_combination (Z * k ^ α * L ^ (1 - α)) * this

/-- The period utility `u(c, L) = c^{1−η}(1 − L)^{θ(1−η)}/(1 − η)` of the time-to-build model. -/
noncomputable def ttbU (η θ c L : ℝ) : ℝ := c ^ (1 - η) * (1 - L) ^ (θ * (1 - η)) / (1 - η)

/-- **(4.35a)** (HM, p. 183): `λ_t = ∂u/∂c = c^{−η}(1 − L)^{θ(1−η)}`. -/
theorem eq_4_35a {η θ c L : ℝ} (hη : η ≠ 1) (hc : 0 < c) :
    HasDerivAt (fun x => ttbU η θ x L) (c ^ (-η) * (1 - L) ^ (θ * (1 - η))) c := by
  have h1 : (1 : ℝ) - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have := ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hc.ne')).mul_const
    ((1 - L) ^ (θ * (1 - η)))).div_const (1 - η)
  convert this using 1
  · rfl
  · rw [show 1 - η - 1 = -η by ring]
    field_simp

/-- **(4.35b)** (HM, p. 183): the marginal disutility of work relative to the marginal utility of
consumption is `θc/(1 − L)`; with the real wage `(1 − α)Zk^αL^{−α}` this is (4.35b). -/
theorem eq_4_35b {η θ c L : ℝ} (hη : η ≠ 1) (hc : 0 < c) (hL : L < 1) :
    HasDerivAt (fun l => ttbU η θ c l)
      (-(θ * c / (1 - L)) * (c ^ (-η) * (1 - L) ^ (θ * (1 - η)))) L := by
  have h1 : (1 : ℝ) - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have h1L : 0 < 1 - L := by linarith
  have hd : HasDerivAt (fun l : ℝ => 1 - l) (-1) L := by
    simpa using (hasDerivAt_id L).const_sub 1
  have := ((hd.rpow_const (p := θ * (1 - η)) (Or.inl h1L.ne')).const_mul
    (c ^ (1 - η))).div_const (1 - η)
  convert this using 1
  · rfl
  · rw [Real.rpow_sub_one h1L.ne', show c ^ (1 - η) = c * c ^ (-η) by
      rw [show 1 - η = 1 + -η by ring, Real.rpow_add hc, Real.rpow_one]]
    field_simp

/-- **(4.35e)** (HM, p. 183): conditions (4.35c) at `t` and `t + 1` and (4.35d) at `t` imply the
Euler equation in the shadow price of capital (for realised paths; `b = β̃/a`, `m_t` the
marginal product `αZ_tk_t^{α−1}L_t^{1−α}`). -/
theorem eq_4_35e {b δ : ℝ} (ω : Fin 4 → ℝ) (lam gam m : ℕ → ℝ) (t : ℕ)
    (hc : ∀ s, 0 = -ω 3 * lam s - b * ω 2 * lam (s + 1) - b ^ 2 * ω 1 * lam (s + 2) -
      b ^ 3 * ω 0 * lam (s + 3) + b ^ 3 * gam (s + 3))
    (hd : 0 = -b ^ 3 * gam (t + 3) + b ^ 4 * (1 - δ) * gam (t + 4) +
      b ^ 4 * lam (t + 4) * m (t + 4)) :
    0 = ω 3 * (b * (1 - δ) * lam (t + 1) - lam t) +
      ω 2 * b * (b * (1 - δ) * lam (t + 2) - lam (t + 1)) +
      ω 1 * b ^ 2 * (b * (1 - δ) * lam (t + 3) - lam (t + 2)) +
      ω 0 * b ^ 3 * (b * (1 - δ) * lam (t + 4) - lam (t + 3)) +
        b ^ 4 * lam (t + 4) * m (t + 4) := by
  have h0 := hc t
  have h1 := hc (t + 1)
  simp only [show t + 1 + 1 = t + 2 by ring, show t + 1 + 2 = t + 3 by ring,
    show t + 1 + 3 = t + 4 by ring] at h1
  linear_combination h0 + hd - (1 - δ) * b * h1

/-- **(4.36)** (HM, p. 184): the transition matrix `A` of the LQ problem in the state
`x = [1, k, s₁, s₂, s₃, ln Z]`. -/
noncomputable def ttbA (a δ ρ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 0, 0, 0, 0, 0;
    0, (1 - δ) / a, 1 / a, 0, 0, 0;
    0, 0, 0, 1 / a, 0, 0;
    0, 0, 0, 0, 1 / a, 0;
    0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, ρ]

/-- **(4.36)** (HM, p. 184): the control matrix `B` for `u = [s₄, L]`. -/
noncomputable def ttbB (a : ℝ) : Matrix (Fin 6) (Fin 2) ℝ :=
  !![0, 0; 0, 0; 0, 0; 0, 0; 1 / a, 0; 0, 0]

/-- **(4.36)** (HM, p. 184): `x_{t+1} = Ax_t + Bu_t + [0, …, 0, ε]ᵀ` reproduces (4.33)–(4.34) in
scaled variables (`ak_{t+1} = (1 − δ)k_t + s_{1t}`, `as_{i,t+1} = s_{i+1,t}`) and the AR(1)
for `ln Z`. -/
theorem eq_4_36 (a δ ρ k s1 s2 s3 s4 lnZ L ε : ℝ) :
    ttbA a δ ρ *ᵥ ![1, k, s1, s2, s3, lnZ] + ttbB a *ᵥ ![s4, L] + ![0, 0, 0, 0, 0, ε] =
      ![1, ((1 - δ) * k + s1) / a, s2 / a, s3 / a, s4 / a, ρ * lnZ + ε] := by
  ext i
  fin_cases i <;>
    simp [ttbA, ttbB] <;> ring

/-- **(4.37)** (HM, p. 184): in the deterministic stationary equilibrium (`Z = 1`, `λ_t = λ > 0`,
`γ_t = γ`), conditions (4.35c) and (4.35d), with the marginal product `αy/k`, give
`y/k = (a − β̃(1 − δ))/(αβ̃)·(ω₁ + (a/β̃)ω₂ + (a/β̃)²ω₃ + (a/β̃)³ω₄)`. -/
theorem eq_4_37 {a bt δ α lam gam yk : ℝ} (ha : 0 < a) (hb : 0 < bt) (hα : 0 < α)
    (hlam : 0 < lam) (ω : Fin 4 → ℝ)
    (hc : 0 = -ω 3 * lam - bt / a * ω 2 * lam - (bt / a) ^ 2 * ω 1 * lam -
      (bt / a) ^ 3 * ω 0 * lam + (bt / a) ^ 3 * gam)
    (hd : 0 = -(bt / a) ^ 3 * gam + (bt / a) ^ 4 * (1 - δ) * gam +
      (bt / a) ^ 4 * lam * (α * yk)) :
    yk = (a - bt * (1 - δ)) / (α * bt) *
      (ω 0 + a / bt * ω 1 + (a / bt) ^ 2 * ω 2 + (a / bt) ^ 3 * ω 3) := by
  have ha' := ha.ne'
  have hb' := hb.ne'
  have hg : gam * (a - bt * (1 - δ)) = bt * lam * α * yk := by
    have h0 : (bt / a) ^ 3 * (gam - bt / a * (1 - δ) * gam - bt / a * lam * (α * yk)) = 0 := by
      linear_combination hd
    have h3 : (bt / a) ^ 3 ≠ 0 := pow_ne_zero 3 (div_ne_zero hb' ha')
    have h4 := (mul_eq_zero.mp h0).resolve_left h3
    field_simp at h4
    linarith
  have hl : gam * bt ^ 3 = lam * (ω 3 * a ^ 3 + bt * ω 2 * a ^ 2 + bt ^ 2 * ω 1 * a +
      bt ^ 3 * ω 0) := by
    field_simp at hc
    linarith
  have key : α * bt ^ 4 * lam * yk = (a - bt * (1 - δ)) * lam *
      (ω 3 * a ^ 3 + bt * ω 2 * a ^ 2 + bt ^ 2 * ω 1 * a + bt ^ 3 * ω 0) := by
    linear_combination (-bt ^ 3) * hg + (a - bt * (1 - δ)) * hl
  have hyk : yk = (a - bt * (1 - δ)) * lam *
      (ω 3 * a ^ 3 + bt * ω 2 * a ^ 2 + bt ^ 2 * ω 1 * a + bt ^ 3 * ω 0) /
        (α * bt ^ 4 * lam) := by
    rw [eq_div_iff (by positivity)]
    linear_combination key
  rw [hyk]
  field_simp
  ring

/-- HM, p. 184: from `(1 − δ)k + s₁ = ak`, new projects are `s₁ = (a + δ − 1)k`. -/
theorem ttb_s1 {a δ k s1 : ℝ} (h : (1 - δ) * k + s1 = a * k) : s1 = (a + δ - 1) * k := by
  linarith

/-- HM, (4.33), p. 182, in the stationary scaled solution: `as_{i,t+1} = s_{i+1,t}` gives
`s₂ = as₁`, `s₃ = a²s₁`, `s₄ = a³s₁`. -/
theorem ttb_pipeline_ss {a s1 s2 s3 s4 : ℝ} (h1 : a * s1 = s2) (h2 : a * s2 = s3)
    (h3 : a * s3 = s4) : s2 = a * s1 ∧ s3 = a ^ 2 * s1 ∧ s4 = a ^ 3 * s1 := by
  refine ⟨h1.symm, ?_, ?_⟩
  · rw [← h2, ← h1]; ring
  · rw [← h3, ← h2, ← h1]; ring

/-- HM, p. 184: total investment per unit of capital,
`i/k = (1/k)Σωᵢsᵢ = (a + δ − 1)Σᵢa^{i−1}ωᵢ`. -/
theorem ttb_ik {a δ k : ℝ} (hk : k ≠ 0) (ω : Fin 4 → ℝ) :
    (ω 0 * ((a + δ - 1) * k) + ω 1 * (a * ((a + δ - 1) * k)) +
        ω 2 * (a ^ 2 * ((a + δ - 1) * k)) + ω 3 * (a ^ 3 * ((a + δ - 1) * k))) / k =
      (a + δ - 1) * ∑ i : Fin 4, a ^ (i : ℕ) * ω i := by
  rw [Fin.sum_univ_four, div_eq_iff hk]
  change _ = (a + δ - 1) * (a ^ 0 * ω 0 + a ^ 1 * ω 1 + a ^ 2 * ω 2 + a ^ 3 * ω 3) * k
  ring

/-- HM, p. 184: with `Z = 1`, `y = k^αL^{1−α}` gives `k = L(y/k)^{1/(α−1)}`. -/
theorem ttb_kL {α k L : ℝ} (hα : α < 1) (hk : 0 < k) (hL : 0 < L) :
    k = L * (k ^ α * L ^ (1 - α) / k) ^ (1 / (α - 1)) := by
  have h1 : (α - 1) ≠ 0 := by linarith
  have e : k ^ α * L ^ (1 - α) / k = (k / L) ^ (α - 1) := by
    rw [Real.div_rpow hk.le hL.le, Real.rpow_sub_one hk.ne', show 1 - α = -(α - 1) by ring,
      Real.rpow_neg hL.le]
    field_simp
  rw [e, ← Real.rpow_mul (div_pos hk hL).le, mul_one_div_cancel h1, Real.rpow_one]
  field_simp

/-- HM, p. 184: the stationary (4.35b) `θc/(1 − L) = (1 − α)y/L` determines hours,
`L = (1 − α)(y/c)/(θ + (1 − α)(y/c))`. -/
theorem ttb_L {θ α c y L : ℝ} (hc : 0 < c) (hL0 : 0 < L) (hL1 : L < 1) (hθ : 0 < θ)
    (h : θ * c / (1 - L) = (1 - α) * y / L) :
    L = (1 - α) * (y / c) / (θ + (1 - α) * (y / c)) := by
  have h1 : (1 - L) ≠ 0 := by linarith
  field_simp at h
  have hden : θ + (1 - α) * (y / c) ≠ 0 := by
    have : (1 - α) * y = θ * c * L / (1 - L) := by field_simp; linarith
    have hpos : 0 < (1 - α) * (y / c) := by
      rw [← mul_div_assoc, this]; positivity
    linarith
  rw [eq_div_iff hden]
  field_simp
  linarith

end HM.PerturbationApplications
