/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field

/-!
# Direct computation of the steady state: backward shooting

Heer and Maußner (HM), §10.2.3, pp. 552–554.

In the steady state prices are constant, `R = 1 + r`, the net wage is `W = (1 − τ)w`. The labour
condition (10.14a) gives `1 − l^s = γc^s/W`, so the worker's non-capital income is
`Wl^s = W − γc^s` (`eq_10_14a_income`), and the Euler equations become power equations in
consumption: (10.16) for retirees `(c^s)^{−η} = βR(c^{s+1})^{−η}`, (10.14b) for workers
`(c^s)^{e} = βR(c^{s+1})^{e}` with `e = γ(1 − η) − η` (`eq_10_14b_power`), and (10.15) at the
retirement age `(c^{T^W})^{e}(γ/W)^{γ(1−η)} = βR(c^{T^W+1})^{−η}` (`eq_10_15_power`). Solved
backward, `c^s = (βR)^{1/e}c^{s+1}` (`euler_power_iff`).

The book's procedure is a map: guess `k^T`, set `c^T = Rk^T + pen` (since `k^{T+1} = 0`), solve
each Euler equation backward for `c^s` and each budget for `k^s`; the steady state is a root of
`k^T ↦ k^1`. Proved: every profile satisfying the budgets, Euler equations and `k^{T+1} = 0` is
the backward-shooting profile from its own `k^T` (`shooting_backward_unique`), the shooting profile
satisfies all equations (`shooting_backward_spec`), so the steady-state profiles with `k^1 = 0`
are exactly the shooting profiles of the roots of `k^T ↦ k^1` (`shooting_steady_state_iff`); the
map is continuous when the backward Euler and income maps are (`shooting_continuous`), so a sign
change gives a root (`shooting_root_exists`).

Departure (p. 553). The book says that with endogenous labour one "cannot start with a guess of
`k²` given `k¹ = 0` and iterate forwards". In exact arithmetic one can: the budget and (10.14a)
determine `c^s` from `(k^s, k^{s+1})` (`(1 + γ)c^s = Rk^s + W − k^{s+1}`), and every Euler
equation determines a positive `c^{s+1}` from `c^s`; hence a profile with positive consumption
is determined by `(k¹, k²)` (`shooting_forward_determined`, `shooting_forward_endogenous`). The
claim can only concern the numerical behaviour of forward iteration.
-/

namespace HM.OLGPerfectForesight

/-- HM, (10.14a), p. 552: with `γc^s/(1 − l^s) = W` the worker's labour income is
`Wl^s = W − γc^s`. -/
theorem eq_10_14a_income {γ W c l : ℝ} (hl : l ≠ 1)
    (h : W = γ * c / (1 - l)) : W * l = W - γ * c := by
  have hx : (1 - l) ≠ 0 := sub_ne_zero.2 (Ne.symm hl)
  rw [h]
  field_simp
  ring

/-- Solving a power Euler equation: for `c, c' > 0`, `x = βR > 0` and `e ≠ 0`,
`c^e = x·c'^e ⟺ c = x^{1/e}c'`. -/
theorem euler_power_iff {e x c c' : ℝ} (he : e ≠ 0) (hx : 0 < x) (hc : 0 < c) (hc' : 0 < c') :
    c ^ e = x * c' ^ e ↔ c = x ^ (1 / e) * c' := by
  constructor
  · intro h
    have := congrArg (fun y => y ^ (1 / e)) h
    rw [Real.mul_rpow hx.le (Real.rpow_nonneg hc'.le _), one_div, Real.rpow_rpow_inv hc.le he,
      Real.rpow_rpow_inv hc'.le he] at this
    rw [this, one_div]
  · intro h
    rw [h, Real.mul_rpow (Real.rpow_nonneg hx.le _) hc'.le, ← Real.rpow_mul hx.le, one_div,
      inv_mul_cancel₀ he, Real.rpow_one]

/-- HM, (10.16), p. 553: the retiree's Euler equation `1/β = ((c^{s+1})^{−η}/(c^s)^{−η})(1 + r)`
is `(c^s)^{−η} = β(1 + r)(c^{s+1})^{−η}`. -/
theorem eq_10_16_power {β η r c c' : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    1 / β = c' ^ (-η) / c ^ (-η) * (1 + r) ↔ c ^ (-η) = β * (1 + r) * c' ^ (-η) := by
  have h1 : 0 < c ^ (-η) := Real.rpow_pos_of_pos hc _
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    have hne : β * (1 + r) * c' ^ (-η) ≠ 0 := h ▸ h1.ne'
    have h2 : 1 + r ≠ 0 := fun h0 => hne (by rw [h0]; ring)
    have h3 : c' ^ (-η) ≠ 0 := fun h0 => hne (by rw [h0]; ring)
    rw [h]
    field_simp

/-- HM, (10.14b), p. 552: with `1 − l = γc/W` the worker's Euler equation (10.7b),
`(c^s)^{−η}(1 − l^s)^{γ(1−η)} = β(1 + r)(c^{s+1})^{−η}(1 − l^{s+1})^{γ(1−η)}`, is the power equation
`(c^s)^{e} = β(1 + r)(c^{s+1})^{e}` with `e = γ(1 − η) − η`. -/
theorem eq_10_14b_power {β η γ W r c c' : ℝ} (hγ : 0 < γ) (hW : 0 < W) (hc : 0 < c)
    (hc' : 0 < c') :
    c ^ (-η) * (γ * c / W) ^ (γ * (1 - η))
        = β * (1 + r) * (c' ^ (-η) * (γ * c' / W) ^ (γ * (1 - η)))
      ↔ c ^ (γ * (1 - η) - η) = β * (1 + r) * c' ^ (γ * (1 - η) - η) := by
  have hq : 0 < (γ / W) ^ (γ * (1 - η)) := Real.rpow_pos_of_pos (div_pos hγ hW) _
  have key : ∀ x : ℝ, 0 < x → x ^ (-η) * (γ * x / W) ^ (γ * (1 - η))
      = (γ / W) ^ (γ * (1 - η)) * x ^ (γ * (1 - η) - η) := by
    intro x hx
    rw [show γ * x / W = γ / W * x by ring, Real.mul_rpow (div_pos hγ hW).le hx.le,
      show γ * (1 - η) - η = -η + γ * (1 - η) by ring, Real.rpow_add hx]
    ring
  rw [key c hc, key c' hc']
  constructor
  · intro h
    have : (γ / W) ^ (γ * (1 - η)) * (c ^ (γ * (1 - η) - η) - β * (1 + r) * c' ^ (γ * (1 - η) - η))
        = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hq.ne'
    · linarith
  · intro h
    rw [h]
    ring

/-- HM, (10.15), p. 553: at the last working age, with `1 − l^{T^W} = γc/W` and `l^{T^W+1} = 0`,
the Euler equation is `(c^{T^W})^{e}(γ/W)^{γ(1−η)} = β(1 + r)(c^{T^W+1})^{−η}`. -/
theorem eq_10_15_power {β η γ W r c c' : ℝ} (hγ : 0 < γ) (hW : 0 < W) (hc : 0 < c) :
    c ^ (-η) * (γ * c / W) ^ (γ * (1 - η)) = β * (1 + r) * c' ^ (-η)
      ↔ (γ / W) ^ (γ * (1 - η)) * c ^ (γ * (1 - η) - η) = β * (1 + r) * c' ^ (-η) := by
  rw [show γ * c / W = γ / W * c by ring, Real.mul_rpow (div_pos hγ hW).le hc.le,
    show γ * (1 - η) - η = -η + γ * (1 - η) by ring, Real.rpow_add hc]
  constructor <;> intro h <;> linarith

/-- A positive solution of a power equation is unique: `y^f = y'^f`, `y, y' > 0`, `f ≠ 0` imply
`y = y'`. Each Euler equation (10.14b)–(10.16) therefore determines `c^{s+1} > 0` from `c^s`. -/
theorem euler_forward_unique {f y y' : ℝ} (hf : f ≠ 0) (hy : 0 < y) (hy' : 0 < y')
    (h : y ^ f = y' ^ f) : y = y' := by
  have := congrArg (fun z => z ^ f⁻¹) h
  rwa [Real.rpow_rpow_inv hy.le hf, Real.rpow_rpow_inv hy'.le hf] at this

/-- HM, p. 553: backward consumption. `shootC B T R pen kT m` is `c^{T−m}`: `c^T = Rk^T + pen`
(the budget at age `T` with `k^{T+1} = 0`), and `c^s = B_s(c^{s+1})`, the Euler equation at age
`s` solved backward. -/
noncomputable def shootC (B : ℕ → ℝ → ℝ) (T : ℕ) (R pen kT : ℝ) : ℕ → ℝ
  | 0 => R * kT + pen
  | m + 1 => B (T - (m + 1)) (shootC B T R pen kT m)

/-- HM, p. 553: backward wealth. `shootK B Y T R pen kT m` is `k^{T−m}`, from the budget
`k^{s+1} = Rk^s + Y_s(c^s) − c^s` solved for `k^s` (`Y_s` is non-capital income as a function
of consumption: `W − γc` for workers by (10.14a), `pen` for retirees). -/
noncomputable def shootK (B Y : ℕ → ℝ → ℝ) (T : ℕ) (R pen kT : ℝ) : ℕ → ℝ
  | 0 => kT
  | m + 1 => (shootC B T R pen kT (m + 1) + shootK B Y T R pen kT m
      - Y (T - (m + 1)) (shootC B T R pen kT (m + 1))) / R

/-- HM, §10.2.3, p. 553: a profile satisfying the terminal budget `c^T = Rk^T + pen`, the budgets
`k^{s+1} = Rk^s + Y_s(c^s) − c^s` and the backward-solved Euler equations `c^s = B_s(c^{s+1})`
(`1 ≤ s < T`) is the backward-shooting profile from its own `k^T`. -/
theorem shooting_backward_unique {B Y : ℕ → ℝ → ℝ} {T : ℕ} {R pen : ℝ} {k c : ℕ → ℝ}
    (hR : R ≠ 0) (hT : c T = R * k T + pen)
    (hbud : ∀ s, 1 ≤ s → s < T → k (s + 1) = R * k s + Y s (c s) - c s)
    (heul : ∀ s, 1 ≤ s → s < T → c s = B s (c (s + 1))) :
    ∀ m, m < T → c (T - m) = shootC B T R pen (k T) m ∧ k (T - m) = shootK B Y T R pen (k T) m := by
  intro m
  induction m with
  | zero => intro _; exact ⟨by simp [shootC, hT], by simp [shootK]⟩
  | succ m ih =>
    intro hm
    obtain ⟨hc, hk⟩ := ih (by omega)
    have hs : T - (m + 1) + 1 = T - m := by omega
    have hc' : c (T - (m + 1)) = shootC B T R pen (k T) (m + 1) := by
      rw [heul _ (by omega) (by omega), hs, hc]
      rfl
    refine ⟨hc', ?_⟩
    have hb := hbud (T - (m + 1)) (by omega) (by omega)
    rw [hs] at hb
    simp only [shootK]
    rw [← hc', ← hk, hb]
    field_simp
    ring

/-- HM, §10.2.3, p. 553: the shooting profile satisfies the terminal budget, every budget and
every Euler equation: with `s = T − (m + 1)`, `k^{s+1} = Rk^s + Y_s(c^s) − c^s` and
`c^s = B_s(c^{s+1})`. -/
theorem shooting_backward_spec (B Y : ℕ → ℝ → ℝ) (T : ℕ) {R : ℝ} (pen kT : ℝ) (hR : R ≠ 0)
    (m : ℕ) :
    shootC B T R pen kT 0 = R * shootK B Y T R pen kT 0 + pen ∧
    shootK B Y T R pen kT m = R * shootK B Y T R pen kT (m + 1)
      + Y (T - (m + 1)) (shootC B T R pen kT (m + 1)) - shootC B T R pen kT (m + 1) ∧
    shootC B T R pen kT (m + 1) = B (T - (m + 1)) (shootC B T R pen kT m) := by
  refine ⟨rfl, ?_, rfl⟩
  simp only [shootK]
  field_simp
  ring

/-- HM, §10.2.3, p. 553 (the steady state as the root of `k^T ↦ k^1`): a profile satisfying all
the steady-state equations has `k^1 = 0` iff its `k^T` is a root of the shooting map. -/
theorem shooting_steady_state_iff {B Y : ℕ → ℝ → ℝ} {T : ℕ} {R pen : ℝ} {k c : ℕ → ℝ}
    (hT1 : 1 ≤ T) (hR : R ≠ 0) (hT : c T = R * k T + pen)
    (hbud : ∀ s, 1 ≤ s → s < T → k (s + 1) = R * k s + Y s (c s) - c s)
    (heul : ∀ s, 1 ≤ s → s < T → c s = B s (c (s + 1))) :
    k 1 = 0 ↔ shootK B Y T R pen (k T) (T - 1) = 0 := by
  have := (shooting_backward_unique hR hT hbud heul (T - 1) (by omega)).2
  rw [show T - (T - 1) = 1 by omega] at this
  rw [this]

/-- HM, p. 554: the shooting map `k^T ↦ (c^{T−m}, k^{T−m})` is continuous when every backward
Euler map `B_s` and income map `Y_s` is continuous. -/
theorem shooting_continuous {B Y : ℕ → ℝ → ℝ} (T : ℕ) (R pen : ℝ) (hB : ∀ s, Continuous (B s))
    (hY : ∀ s, Continuous (Y s)) (m : ℕ) :
    Continuous (fun kT => shootC B T R pen kT m) ∧
      Continuous (fun kT => shootK B Y T R pen kT m) := by
  induction m with
  | zero => exact ⟨(continuous_const.mul continuous_id).add continuous_const, continuous_id⟩
  | succ m ih =>
    have hc : Continuous (fun kT => shootC B T R pen kT (m + 1)) := (hB _).comp ih.1
    refine ⟨hc, ?_⟩
    exact ((hc.add ih.2).sub ((hY _).comp hc)).div_const R

/-- HM, p. 554: a sign change of `k^1(k^T)` on `[a, b]` gives a steady-state guess `k^T ∈ [a, b]`
whose shooting profile has `k^1 = 0` (the root that the secant iteration of p. 554 seeks). -/
theorem shooting_root_exists {B Y : ℕ → ℝ → ℝ} (T : ℕ) (R pen : ℝ) (hB : ∀ s, Continuous (B s))
    (hY : ∀ s, Continuous (Y s)) {a b : ℝ} (hab : a ≤ b)
    (ha : shootK B Y T R pen a (T - 1) ≤ 0) (hb : 0 ≤ shootK B Y T R pen b (T - 1)) :
    ∃ kT ∈ Set.Icc a b, shootK B Y T R pen kT (T - 1) = 0 := by
  have hcont := (shooting_continuous T R pen hB hY (T - 1)).2
  exact intermediate_value_Icc hab hcont.continuousOn ⟨ha, hb⟩

/-- HM, p. 553 (corrected): forward determination. Two profiles with positive consumption that
satisfy the same budgets `k^{s+1} = Rk^s + Y_s(c^s) − c^s` (with `c ↦ c − Y_s(c)` injective) and
the same Euler relations `E_s(c^s, c^{s+1})` (which determine a positive `c^{s+1}` from `c^s`), and
that agree on `k¹, k²`, agree on all of `k¹, …, k^T`. -/
theorem shooting_forward_determined {Y : ℕ → ℝ → ℝ} {E : ℕ → ℝ → ℝ → Prop} {T : ℕ} {R : ℝ}
    {k c k' c' : ℕ → ℝ}
    (hY : ∀ s x x', x - Y s x = x' - Y s x' → x = x')
    (hE : ∀ s x y y', 0 < y → 0 < y' → E s x y → E s x y' → y = y')
    (hc : ∀ s, 1 ≤ s → s ≤ T → 0 < c s) (hc' : ∀ s, 1 ≤ s → s ≤ T → 0 < c' s)
    (hbud : ∀ s, 1 ≤ s → s < T → k (s + 1) = R * k s + Y s (c s) - c s)
    (hbud' : ∀ s, 1 ≤ s → s < T → k' (s + 1) = R * k' s + Y s (c' s) - c' s)
    (heul : ∀ s, 1 ≤ s → s < T → E s (c s) (c (s + 1)))
    (heul' : ∀ s, 1 ≤ s → s < T → E s (c' s) (c' (s + 1)))
    (h1 : k 1 = k' 1) (h2 : k 2 = k' 2) :
    ∀ s, 1 ≤ s → s ≤ T → k s = k' s := by
  have hcs : ∀ s, 1 ≤ s → s < T → k s = k' s → k (s + 1) = k' (s + 1) → c s = c' s := by
    intro s hs1 hsT hks hks1
    apply hY s
    have e1 := hbud s hs1 hsT
    have e2 := hbud' s hs1 hsT
    rw [hks, hks1] at e1
    linarith
  have key : ∀ n, n + 2 ≤ T → k (n + 1) = k' (n + 1) ∧ k (n + 2) = k' (n + 2) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨h1, h2⟩
    | succ n ih =>
      intro hn
      obtain ⟨ha, hb⟩ := ih (by omega)
      refine ⟨hb, ?_⟩
      have hc1 : c (n + 1) = c' (n + 1) := hcs (n + 1) (by omega) (by omega) ha hb
      have hc2 : c (n + 2) = c' (n + 2) := by
        have e1 := heul (n + 1) (by omega) (by omega)
        have e2 := heul' (n + 1) (by omega) (by omega)
        rw [hc1] at e1
        exact hE _ _ _ _ (hc _ (by omega) (by omega)) (hc' _ (by omega) (by omega)) e1 e2
      have b1 := hbud (n + 2) (by omega) (by omega)
      have b2 := hbud' (n + 2) (by omega) (by omega)
      rw [show n + 1 + 2 = n + 2 + 1 by ring, b1, b2, hb, hc2]
  intro s hs1 hsT
  rcases Nat.lt_or_ge s 2 with h | h
  · rw [show s = 1 by omega]; exact h1
  · have := (key (s - 2) (by omega)).2
    rwa [show s - 2 + 2 = s by omega] at this

/-- HM, p. 553 (corrected), for the model of §10.2: the income maps `Y(c) = W − γc` (workers,
from (10.14a)) and `Y(c) = pen` (retirees) make `c ↦ c − Y(c)` injective, and the Euler relations
`x^{e} κ = βR y^{f}` with `f ≠ 0` (the forms of (10.14b), (10.15), (10.16)) determine `y > 0`;
so the steady-state profile is determined forward by `(k¹, k²)`, labour being endogenous. -/
theorem shooting_forward_endogenous {T TW : ℕ} {R W γ pen : ℝ} {e κ f : ℕ → ℝ}
    {k c k' c' : ℕ → ℝ} (hγ : 0 < γ) (hf : ∀ s, f s ≠ 0) (hβR : 0 < R)
    (hc : ∀ s, 1 ≤ s → s ≤ T → 0 < c s) (hc' : ∀ s, 1 ≤ s → s ≤ T → 0 < c' s)
    (hbud : ∀ s, 1 ≤ s → s < T →
      k (s + 1) = R * k s + (if s ≤ TW then W - γ * c s else pen) - c s)
    (hbud' : ∀ s, 1 ≤ s → s < T →
      k' (s + 1) = R * k' s + (if s ≤ TW then W - γ * c' s else pen) - c' s)
    (heul : ∀ s, 1 ≤ s → s < T → c s ^ e s * κ s = R * c (s + 1) ^ f s)
    (heul' : ∀ s, 1 ≤ s → s < T → c' s ^ e s * κ s = R * c' (s + 1) ^ f s)
    (h1 : k 1 = k' 1) (h2 : k 2 = k' 2) :
    ∀ s, 1 ≤ s → s ≤ T → k s = k' s := by
  refine shooting_forward_determined (Y := fun s x => if s ≤ TW then W - γ * x else pen)
    (E := fun s x y => x ^ e s * κ s = R * y ^ f s) ?_ ?_ hc hc' hbud hbud' heul heul' h1 h2
  · intro s x x' h
    split_ifs at h with hs
    · nlinarith
    · linarith
  · intro s x y y' hy hy' e1 e2
    rw [e1] at e2
    have : y ^ f s = y' ^ f s := by
      have := mul_left_cancel₀ hβR.ne' e2
      exact this
    exact euler_forward_unique (hf s) hy hy' this

end HM.OLGPerfectForesight
