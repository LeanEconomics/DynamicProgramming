/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMStationaryDistributions.Lottery
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Guessing a finite time path for the factor prices (HM §9.3.2, Algorithm 9.3.2)

Heer and Maußner (HM), §9.3.2, pp. 500–505 (Ríos-Rull's method).

* Step 4, backward induction (9.19): from the terminal value `v_T` (the new stationary value
  function), `v_t = T_t v_{t+1}` for `t = T − 1, …, 0`, where `T_t` is the Bellman operator at
  the guessed period-`t` prices (`ps_value`, `eq_9_19`, `ps_value_terminal`); the path is
  uniquely determined (`alg_9_3_2_step4_unique`), and if the prices are at their stationary
  values in every period, `v_t = v_T` throughout (`alg_9_3_2_stationary`).
* Step 5, forward simulation: the distribution path `f_{t+1} = f_t Q_t` with the period-`t`
  lottery kernels of Ch 8 preserves mass, and `K_{t+1}` is the mean of the assets chosen in `t`
  (`alg_9_3_2_step5`).
* Step 6, the damped (tâtonnement) update `Kⁱ = (1 − φ)Kⁱ⁻¹ + φK̃ⁱ` on the interior periods
  `t = 1, …, T − 1`, p. 503 (`ps_damp`): its fixed points are exactly the paths reproduced by the
  simulation (`p503_damped_fixed_iff`); if the guess-to-simulation map `Φ` is a sup-norm
  contraction with modulus `q < 1`, the damped map is one with modulus `1 − φ(1 − q)`
  (`ps_damp_dist_le`) and the iteration converges to the unique consistent path
  (`ps_damp_converges`). Damping can make a non-convergent iteration converge
  (`ps_damping_example`). The book states no convergence claim for Algorithm 9.3.2.
-/

namespace HM.DistributionDynamics

open Finset Matrix

variable {X : Type*}

/-- Backward induction from the terminal value `v_T`: `ps_back k` is the value `k` periods
before `T`. -/
def ps_back (Tt : ℕ → X → X) (T : ℕ) (vT : X) : ℕ → X
  | 0 => vT
  | k + 1 => Tt (T - (k + 1)) (ps_back Tt T vT k)

/-- HM, Algorithm 9.3.2, Step 4, p. 502: the period-`t` value function of the backward
induction (9.19), `v_t = ps_back (T − t)`. -/
def ps_value (Tt : ℕ → X → X) (T : ℕ) (vT : X) (t : ℕ) : X := ps_back Tt T vT (T - t)

/-- HM, Algorithm 9.3.2, Step 4: the recursion starts at the stationary value, `v_T = v_T`. -/
theorem ps_value_terminal (Tt : ℕ → X → X) (T : ℕ) (vT : X) : ps_value Tt T vT T = vT := by
  simp [ps_value, ps_back]

/-- HM, (9.19), p. 502: `v_t = T_t v_{t+1}` for `t < T`, with `T_t` the Bellman operator at the
period-`t` prices `(r_t, w_t, b_t, τ_t)`. -/
theorem eq_9_19 (Tt : ℕ → X → X) {T t : ℕ} (vT : X) (ht : t < T) :
    ps_value Tt T vT t = Tt t (ps_value Tt T vT (t + 1)) := by
  have e : T - t = (T - (t + 1)) + 1 := by omega
  rw [ps_value, e, ps_back]
  congr 1
  omega

/-- HM, Algorithm 9.3.2, Step 4: the backward induction determines the value functions: any
path with `v_T` given and `v_t = T_t v_{t+1}` for `t < T` is `ps_value`. -/
theorem alg_9_3_2_step4_unique (Tt : ℕ → X → X) {T : ℕ} (vT : X) {v : ℕ → X} (hT : v T = vT)
    (hv : ∀ t, t < T → v t = Tt t (v (t + 1))) : ∀ t, t ≤ T → v t = ps_value Tt T vT t := by
  have key : ∀ k, k ≤ T → v (T - k) = ps_back Tt T vT k := by
    intro k
    induction k with
    | zero => intro _; simpa [ps_back] using hT
    | succ k ih =>
      intro hk
      have e : T - k = T - (k + 1) + 1 := by omega
      rw [hv _ (by omega), ← e, ih (by omega), ps_back]
  intro t ht
  have := key (T - t) (by omega)
  rwa [show T - (T - t) = t by omega] at this

/-- HM, p. 502: if the guessed prices equal the stationary prices in every period (`T_t = T*`)
and `v_T` is the stationary value function (`T* v_T = v_T`), the backward induction stays at
`v_T` in every period. -/
theorem alg_9_3_2_stationary {Ts : X → X} {T : ℕ} {vT : X} (hfix : Ts vT = vT) (t : ℕ) :
    ps_value (fun _ => Ts) T vT t = vT := by
  unfold ps_value
  generalize T - t = k
  induction k with
  | zero => rfl
  | succ k ih => simp only [ps_back, ih, hfix]

variable {E : Type*} [Fintype E] {n : ℕ}

/-- HM, Algorithm 9.3.2, Step 5, p. 502: simulating the distribution forward with the lottery
kernels `Q_t` of the period-`t` policies (Ch 8, Algorithm 8.4.3), `f_{t+1} = f_t Q_t`, keeps
total mass `Σ f_t = Σ f₀` and gives `K_{t+1} = Σ f_t(ε, aᵢ) a′_t(ε, aᵢ)`. -/
theorem alg_9_3_2_step5 {pr : E → E → ℝ} (hpr1 : ∀ e, ∑ e', pr e e' = 1) {a : ℕ → ℝ}
    (ha : StrictMono a) {σ : ℕ → E → ℕ → ℝ} {J : ℕ → E → ℕ → ℕ}
    (hJ : ∀ t e (i : Fin (n + 2)), J t e i ≤ n) {f : ℕ → E × Fin (n + 2) → ℝ}
    (hf : ∀ t, f (t + 1) = f t ᵥ* HM.StationaryDistributions.lotteryKernel pr a (σ t) (J t)) :
    ∀ t, (∑ x, f t x = ∑ x, f 0 x) ∧ ∑ z, f (t + 1) z * a z.2 = ∑ x, f t x * σ t x.1 x.2 := by
  intro t
  refine ⟨?_, ?_⟩
  · induction t with
    | zero => rfl
    | succ t ih => rw [hf, HM.StationaryDistributions.alg_8_4_3_mass hpr1 ha (hJ t), ih]
  · rw [hf, HM.StationaryDistributions.alg_8_4_3_mean hpr1 ha (hJ t)]

/-- HM, p. 503: the damped update of the interior capital path `(K₁, …, K_{T−1})`,
`Kⁱ = (1 − φ)Kⁱ⁻¹ + φK̃ⁱ`, where `K̃ⁱ = Φ(Kⁱ⁻¹)` is the path simulated under the guess. -/
def ps_damp {m : ℕ} (φ : ℝ) (Φ : (Fin m → ℝ) → Fin m → ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun t => (1 - φ) * x t + φ * Φ x t

/-- HM, p. 503: for `φ ≠ 0` a path is a fixed point of the damped update iff the simulation
reproduces it, `K̃ = K`. -/
theorem p503_damped_fixed_iff {m : ℕ} {φ : ℝ} (hφ : φ ≠ 0) (Φ : (Fin m → ℝ) → Fin m → ℝ)
    (x : Fin m → ℝ) : ps_damp φ Φ x = x ↔ Φ x = x := by
  constructor
  · intro h
    funext t
    have ht := congrFun h t
    simp only [ps_damp] at ht
    have : φ * (Φ x t - x t) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hφ
    · linarith
  · intro h
    funext t
    simp only [ps_damp, h]
    ring

/-- HM, p. 503: if `Φ` is `q`-Lipschitz in the sup norm and `0 ≤ φ ≤ 1`, the damped update is
`(1 − φ + φq)`-Lipschitz. -/
theorem ps_damp_dist_le {m : ℕ} {φ q : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (hq : 0 ≤ q)
    {Φ : (Fin m → ℝ) → Fin m → ℝ} (hΦ : ∀ x y, dist (Φ x) (Φ y) ≤ q * dist x y)
    (x y : Fin m → ℝ) : dist (ps_damp φ Φ x) (ps_damp φ Φ y) ≤ (1 - φ + φ * q) * dist x y := by
  have h1 : 0 ≤ 1 - φ := by linarith
  refine (dist_pi_le_iff (mul_nonneg (by nlinarith) dist_nonneg)).2 fun t => ?_
  rw [Real.dist_eq]
  have e : ps_damp φ Φ x t - ps_damp φ Φ y t = (1 - φ) * (x t - y t) + φ * (Φ x t - Φ y t) := by
    simp only [ps_damp]; ring
  rw [e]
  have hx : |x t - y t| ≤ dist x y := by rw [← Real.dist_eq]; exact dist_le_pi_dist x y t
  have hΦt : |Φ x t - Φ y t| ≤ q * dist x y := by
    rw [← Real.dist_eq]; exact (dist_le_pi_dist _ _ t).trans (hΦ x y)
  calc |(1 - φ) * (x t - y t) + φ * (Φ x t - Φ y t)|
      ≤ |(1 - φ) * (x t - y t)| + |φ * (Φ x t - Φ y t)| := abs_add_le _ _
    _ = (1 - φ) * |x t - y t| + φ * |Φ x t - Φ y t| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg hφ0]
    _ ≤ (1 - φ) * dist x y + φ * (q * dist x y) :=
        add_le_add (mul_le_mul_of_nonneg_left hx h1) (mul_le_mul_of_nonneg_left hΦt hφ0)
    _ = (1 - φ + φ * q) * dist x y := by ring

/-- HM, p. 503: if the guess-to-simulation map `Φ` is a sup-norm contraction (`q < 1`) and
`0 < φ ≤ 1`, the damped iteration converges from every initial guess to the unique path with
`Φ(K) = K`, the transition path consistent with the simulation. -/
theorem ps_damp_converges {m : ℕ} {φ q : ℝ} (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q < 1) {Φ : (Fin m → ℝ) → Fin m → ℝ} (hΦ : ∀ x y, dist (Φ x) (Φ y) ≤ q * dist x y) :
    ∃! K : Fin m → ℝ, Φ K = K ∧
      ∀ K₀, Filter.Tendsto (fun i => (ps_damp φ Φ)^[i] K₀) Filter.atTop (nhds K) := by
  have hm0 : 0 ≤ 1 - φ + φ * q := by nlinarith
  have hm1 : 1 - φ + φ * q < 1 := by nlinarith
  have hc : ContractingWith ⟨1 - φ + φ * q, hm0⟩ (ps_damp φ Φ) :=
    ⟨NNReal.coe_lt_coe.1 (by rw [NNReal.coe_one]; exact hm1),
      LipschitzWith.of_dist_le_mul fun x y => ps_damp_dist_le hφ0.le hφ1 hq0 hΦ x y⟩
  refine ⟨ContractingWith.fixedPoint _ hc, ⟨(p503_damped_fixed_iff hφ0.ne' Φ _).1
    (ContractingWith.fixedPoint_isFixedPt hc),
    fun K₀ => ContractingWith.tendsto_iterate_fixedPoint hc K₀⟩, fun K hK => ?_⟩
  exact ContractingWith.fixedPoint_unique hc ((p503_damped_fixed_iff hφ0.ne' Φ K).2 hK.1)

/-- HM, p. 503: damping can be essential. For `Φ(K) = −K` (modulus one) the undamped iteration
alternates between `K₀` and `−K₀` and does not converge for `K₀ ≠ 0`, while the damped update
with `φ = 1/2` reaches the consistent path `0` in one step. -/
theorem ps_damping_example {m : ℕ} (K₀ : Fin m → ℝ) :
    (∀ i : ℕ, (fun K : Fin m → ℝ => -K)^[2 * i + 1] K₀ = -K₀) ∧
      ps_damp (1 / 2) (fun K => -K) K₀ = 0 := by
  refine ⟨fun i => ?_, ?_⟩
  · induction i with
    | zero => simp
    | succ i ih =>
      rw [show 2 * (i + 1) + 1 = 2 + (2 * i + 1) by ring, Function.iterate_add_apply, ih]
      simp
  · funext t
    simp only [ps_damp, Pi.neg_apply, Pi.zero_apply]
    ring

end HM.DistributionDynamics
