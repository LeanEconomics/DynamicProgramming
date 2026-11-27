/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSIncentivesInsurance.Profits
import RecursiveContracts.LCAutarky
import Mathlib.Analysis.Convex.Jensen

/-!
# Exercises 21.1–21.5 (LS pp. 926–932)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th ed., Exercises 21.1–21.5.

* **21.1** (a)–(b): the insurer's cost function with enforcement,
  `C(v, i) = u⁻¹((1 − β)v)/(1 − β) − Aᵢ` with `Aᵢ = yᵢ + βΣⱼ Pᵢⱼ Aⱼ` the present value of the
  endowment, satisfies the Bellman equation: no feasible `(c, {wⱼ})` costs less, and constant
  consumption with `wⱼ = v` attains it (`exercise_21_1_ab`); (c) the autarky Bellman equation
  (`exercise_21_1_c`, from Miao's `lc_autarky_recursion`); (d) is Miao's `lc_BellmanAt`.
* **21.4** (a): one step on the Bellman equation (1)–(5) is a linear program (`exercise_21_4_a`);
  (b) the printed `b_min = 1 − y_max + .33` lies outside `(a − y_S, b]`; `a − y_max + .33` is
  meant (`exercise_21_4_b_bmin`); the planner can extract at most `y_S − a`, not `a − y_S`
  (`exercise_21_4_extract`).
* **21.5** (the IMF): (a) the IMF's problem is the moneylender's with `u(c) = −W(−c)`, `y = −g`
  (`exercise_21_5_a`); (c) the tax distortion `W(T_t)` is nonincreasing along a history
  (`exercise_21_5_c`); (d) the IMF earns strictly positive expected profits at `v_aut`
  (`exercise_21_5_d`).
* Exercises 21.2, 21.3 and 21.4(b)–(d) are computational (Matlab); their analytic content is the
  closed forms of §21.3.3–§21.3.6.
-/

namespace LS.IncentivesInsurance

open Finset

/-- LS, Exercise 21.1(a)–(b), p. 926: with enforceable transfers and Markov endowments, the cost
`C(v, i) = G(v) − Aᵢ`, `G(v) = g((1 − β)v)/(1 − β)` with `g = u⁻¹` convex and increasing and
`Aᵢ = yᵢ + β Σⱼ Pᵢⱼ Aⱼ`, solves the Bellman equation
`C(v, i) = min (c − yᵢ) + β Σⱼ Pᵢⱼ C(wⱼ, j)` s.t. `u(c) + β Σⱼ Pᵢⱼ wⱼ ≥ v`: every feasible
choice costs at least `C(v, i)`, and `c = g((1 − β)v)`, `wⱼ = v` (constant consumption, constant
promised value) attains it. -/
theorem exercise_21_1_ab {ι : Type*} [Fintype ι] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {P : ι → ι → ℝ} (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i, ∑ j, P i j = 1) {u g : ℝ → ℝ}
    (hgu : ∀ c, g (u c) = c) (hug : ∀ x, u (g x) = x) (hg : ConvexOn ℝ Set.univ g)
    (hgm : Monotone g) {y A : ι → ℝ} (hA : ∀ i, A i = y i + β * ∑ j, P i j * A j)
    (i : ι) (v c : ℝ) (w : ι → ℝ) (hPK : v ≤ u c + β * ∑ j, P i j * w j) :
    let C : ℝ → ι → ℝ := fun x j => g ((1 - β) * x) / (1 - β) - A j
    C v i ≤ (c - y i) + β * ∑ j, P i j * C (w j) j ∧
      C v i = (g ((1 - β) * v) - y i) + β * ∑ j, P i j * C v j ∧
      u (g ((1 - β) * v)) + β * ∑ j, P i j * v = v := by
  intro C
  have h1 : 0 < 1 - β := by linarith
  have hsplit : ∀ x : ι → ℝ, β * ∑ j, P i j * (g ((1 - β) * x j) / (1 - β) - A j) =
      β / (1 - β) * ∑ j, P i j * g ((1 - β) * x j) - β * ∑ j, P i j * A j := by
    intro x
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by field_simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [C]
    rw [hsplit, hA i]
    -- Jensen over the transition probabilities, then two-point convexity
    have hJ := hg.map_sum_le (t := univ) (w := P i) (p := fun j => (1 - β) * w j)
      (fun j _ => hP0 i j) (hP1 i) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hJ
    have h2 := hg.2 (Set.mem_univ (u c)) (Set.mem_univ (∑ j, P i j * ((1 - β) * w j)))
      h1.le hβ0 (by ring)
    simp only [smul_eq_mul, hgu] at h2
    have hmono : g ((1 - β) * v) ≤
        g ((1 - β) * u c + β * ∑ j, P i j * ((1 - β) * w j)) := by
      apply hgm
      have : ∑ j, P i j * ((1 - β) * w j) = (1 - β) * ∑ j, P i j * w j := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      rw [this]
      nlinarith
    have hkey : g ((1 - β) * v) ≤ (1 - β) * c + β * ∑ j, P i j * g ((1 - β) * w j) := by
      linarith [mul_le_mul_of_nonneg_left hJ hβ0]
    have e1 : g ((1 - β) * v) / (1 - β) ≤ c + β / (1 - β) * ∑ j, P i j * g ((1 - β) * w j) := by
      rw [div_le_iff₀ h1]
      have : (c + β / (1 - β) * ∑ j, P i j * g ((1 - β) * w j)) * (1 - β) =
          (1 - β) * c + β * ∑ j, P i j * g ((1 - β) * w j) := by field_simp
      linarith
    linarith
  · simp only [C]
    rw [hsplit (fun _ => v), ← sum_mul, hP1 i, one_mul, hA i]
    field_simp
    ring
  · rw [hug, ← sum_mul, hP1 i]
    ring

/-- LS, Exercise 21.1(c), p. 926: the autarky values solve
`vᵃ(i) = u(yᵢ) + β Σⱼ Pᵢⱼ vᵃ(j)` (Miao's `lc_autarky_recursion`). -/
theorem exercise_21_1_c {ι : Type*} [Fintype ι] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {P : ι → ι → ℝ} (hP : Miao.RecursiveContracts.lc_IsStochastic P) (r : ι → ℝ) (i : ι) :
    Miao.RecursiveContracts.lc_autarky β P r i =
      r i + β * ∑ j, P i j * Miao.RecursiveContracts.lc_autarky β P r j :=
  Miao.RecursiveContracts.lc_autarky_recursion hβ0 hβ1 hP r i

/-- LS, Exercise 21.4(a), p. 930: one step on the Bellman equation (1) is a linear program in
the joint probabilities `X(b, w, y) = Π_v(b, w, y)`: with `Π_v(b, w|y) = X(b, w, y)/Π(y)`, the
constraints (2)–(5) are linear, so the constraint set is convex, and the objective is linear. -/
theorem exercise_21_4_a {B Wg Y : Type*} [Fintype B] [Fintype Wg] [Fintype Y]
    (pr : Y → ℝ) (U : B → Wg → Y → ℝ) (obj : B → Wg → Y → ℝ) (v : ℝ) :
    let feas := fun X : B → Wg → Y → ℝ =>
      v = ∑ b, ∑ w, ∑ y, U b w y * X b w y ∧
      (∀ y yt, ∑ b, ∑ w, U b w y * (X b w yt / pr yt) ≤ ∑ b, ∑ w, U b w y * (X b w y / pr y)) ∧
      (∀ b w y, 0 ≤ X b w y) ∧ ∑ b, ∑ w, ∑ y, X b w y = 1
    Convex ℝ {X | feas X} ∧ ∀ (X₁ X₂ : B → Wg → Y → ℝ) (s t : ℝ),
      ∑ b, ∑ w, ∑ y, obj b w y * (s * X₁ b w y + t * X₂ b w y) =
        s * ∑ b, ∑ w, ∑ y, obj b w y * X₁ b w y + t * ∑ b, ∑ w, ∑ y, obj b w y * X₂ b w y := by
  intro feas
  have lin3 : ∀ (F : B → Wg → Y → ℝ) (X₁ X₂ : B → Wg → Y → ℝ) (s t : ℝ),
      ∑ b, ∑ w, ∑ y, F b w y * (s * X₁ b w y + t * X₂ b w y) =
        s * ∑ b, ∑ w, ∑ y, F b w y * X₁ b w y + t * ∑ b, ∑ w, ∑ y, F b w y * X₂ b w y := by
    intro F X₁ X₂ s t
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have lin2 : ∀ (F : B → Wg → ℝ) (X₁ X₂ : B → Wg → ℝ) (s t : ℝ),
      ∑ b, ∑ w, F b w * (s * X₁ b w + t * X₂ b w) =
        s * ∑ b, ∑ w, F b w * X₁ b w + t * ∑ b, ∑ w, F b w * X₂ b w := by
    intro F X₁ X₂ s t
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  refine ⟨fun X₁ h₁ X₂ h₂ s t hs ht hst => ?_, lin3 obj⟩
  obtain ⟨a1, b1, c1, d1⟩ := h₁
  obtain ⟨a2, b2, c2, d2⟩ := h₂
  have hfun : s • X₁ + t • X₂ = fun b w y => s * X₁ b w y + t * X₂ b w y := by
    funext b w y; simp
  simp only [Set.mem_ofPred_eq, hfun, feas]
  refine ⟨?_, fun y yt => ?_, fun b w y => ?_, ?_⟩
  · rw [lin3, ← a1, ← a2, ← add_mul, hst, one_mul]
  · have e : ∀ z, ∑ b, ∑ w, U b w y * ((s * X₁ b w z + t * X₂ b w z) / pr z) =
        s * ∑ b, ∑ w, U b w y * (X₁ b w z / pr z) + t * ∑ b, ∑ w, U b w y * (X₂ b w z / pr z) := by
      intro z
      have := lin2 (fun b w => U b w y) (fun b w => X₁ b w z / pr z)
        (fun b w => X₂ b w z / pr z) s t
      rw [← this]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [e, e]
    have := b1 y yt
    have := b2 y yt
    nlinarith
  · exact add_nonneg (mul_nonneg hs (c1 b w y)) (mul_nonneg ht (c2 b w y))
  · have := lin3 (fun _ _ _ => 1) X₁ X₂ s t
    simp only [one_mul] at this
    rw [this, d1, d2, mul_one, mul_one, hst]

/-- LS, Exercise 21.4(b), p. 930: the exercise requires `B ⊂ (a − y_S, b]`. With `a = 5`,
`y_max = 15`, the printed `b_min = 1 − y_max + .33 = −13.67` violates `b_min > a − y_S = −10`,
whereas the intended `b_min = a − y_max + .33 = −9.67` satisfies it. -/
theorem exercise_21_4_b_bmin :
    ¬ ((5 : ℝ) - 15 < 1 - 15 + 0.33) ∧ (5 : ℝ) - 15 < 5 - 15 + 0.33 := by
  constructor <;> norm_num

/-- LS, Exercise 21.4, p. 929: since consumption must exceed `a` (`u(c) = (1−γ)⁻¹(c − a)^{1−γ}`),
transfers satisfy `b > a − y`, so the planner extracts `−b < y − a ≤ y_S − a`: the bound is
`y_S − a`, not the printed `a − y_S`. -/
theorem exercise_21_4_extract {a y yS b : ℝ} (hy : y ≤ yS) (hb : a < y + b) : -b < yS - a := by
  linarith

/-- LS, Exercise 21.5(a), p. 931: the IMF's one-step objective `Σₛ πₛ [(Tₛ − gₛ) + βP(wₛ)]` is the
moneylender's (21.3.4) with endowment `y = −g` and "consumption" `c = −T`, and the country's
participation constraint `−W(Tₛ) + βwₛ ≥ −W(gₛ) + βv_aut` is (21.3.6) with `u(c) = −W(−c)`. -/
theorem exercise_21_5_a (β : ℝ) (p g T : ℕ → ℝ) (P W : ℝ → ℝ) (S : ℕ) (w : ℕ → ℝ) (vaut : ℝ) :
    ∑ s ∈ Ioc 0 S, p s * ((T s - g s) + β * P (w s)) =
        ∑ s ∈ Ioc 0 S, p s * (((-g s) - (-T s)) + β * P (w s)) ∧
      ∀ s, (-W (g s) + β * vaut ≤ -W (T s) + β * w s ↔
        (fun c => -W (-c)) (-g s) + β * vaut ≤ (fun c => -W (-c)) (-T s) + β * w s) := by
  refine ⟨sum_congr rfl fun s _ => by ring, fun s => by simp⟩

/-- The record state is nondecreasing in time. -/
theorem ex_record_mono (s : ℕ → ℕ) : Monotone (os_record s) :=
  monotone_nat_of_le_succ fun t => by rw [os_record_succ]; exact le_max_left _ _

/-- LS, Exercise 21.5(c), p. 932: along a history the distortion `W(T_t) = −u(c_t)` is
nonincreasing: by (21.3.27a), `u(c_t) = max{u(c̃), u(c_{s(t)})}` with the record `s(t)`
nondecreasing (taxes "ratchet down"); here `Uⱼ = u(cⱼ)` is increasing in the record state. -/
theorem exercise_21_5_c {U : ℕ → ℝ} (hU : Monotone U) (ut : ℝ) (s : ℕ → ℕ) (WT : ℕ → ℝ)
    (hWT : ∀ t, WT t = -max ut (U (os_record s t))) : Antitone WT := by
  intro t t' h
  rw [hWT, hWT, neg_le_neg_iff]
  exact max_le_max le_rfl (hU (ex_record_mono s h))

/-- LS, Exercise 21.5(d), p. 932: the IMF earns strictly positive expected profits from the
optimal sustainable contract that gives the country `v_aut`. States are labelled by decreasing
expenditure (`g₁ > ⋯ > g_S > 0`) so that `y = −g` increases; `W` is strictly increasing,
strictly convex and continuous on `(0, ∞)`; `S ≥ 2`. -/
theorem exercise_21_5_d {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {p g : ℕ → ℝ} {W : ℝ → ℝ} {S : ℕ}
    (hS : 2 ≤ S) (hp : ∀ k ∈ Ioc 0 S, 0 < p k) (hsum : ∑ k ∈ Ioc 0 S, p k = 1)
    (hg : ∀ k ∈ Ioc 0 S, 0 < g k) (hganti : StrictAntiOn g (Set.Icc 1 S))
    (hWc : StrictConvexOn ℝ (Set.Ioi 0) W) (hWm : StrictMonoOn W (Set.Ioi 0))
    (hWcont : ContinuousOn W (Set.Ioi 0)) :
    ∃ c : ℕ → ℝ, (∀ j ∈ Ioc 0 S, -W (-c j) = os_uc β p (fun k => -W (-(-g k))) j) ∧
      0 < pr_Pvaut β p (fun k => -g k) c S := by
  set u : ℝ → ℝ := fun c => -W (-c) with hu
  have hD : Convex ℝ (Set.Iio (0 : ℝ)) := convex_Iio 0
  have huc : StrictConcaveOn ℝ (Set.Iio 0) u := by
    refine ⟨hD, fun x hx z hz hxz a b ha hb hab => ?_⟩
    have := hWc.2 (Set.mem_Ioi.mpr (neg_pos.mpr (Set.mem_Iio.mp hx)))
      (Set.mem_Ioi.mpr (neg_pos.mpr (Set.mem_Iio.mp hz))) (by intro h; exact hxz (neg_inj.mp h))
      ha hb hab
    simp only [smul_eq_mul, hu] at this ⊢
    rw [show -(a * x + b * z) = a * -x + b * -z by ring]
    linarith
  have hum : StrictMonoOn u (Set.Iio 0) := fun x hx z hz hxz => by
    simp only [hu, neg_lt_neg_iff]
    exact hWm (Set.mem_Ioi.mpr (neg_pos.mpr (Set.mem_Iio.mp hz)))
      (Set.mem_Ioi.mpr (neg_pos.mpr (Set.mem_Iio.mp hx))) (neg_lt_neg hxz)
  have hy : StrictMonoOn (fun k => -g k) (Set.Icc 1 S) := fun a ha b hb hab =>
    neg_lt_neg (hganti ha hb hab)
  have hyD : ∀ k ∈ Ioc 0 S, -g k ∈ Set.Iio (0 : ℝ) := fun k hk => neg_lt_zero.mpr (hg k hk)
  have hsub : Set.Icc (-g 1) (-g S) ⊆ Set.Iio 0 := fun x hx =>
    lt_of_le_of_lt hx.2 (hyD S (mem_Ioc.mpr ⟨by omega, le_rfl⟩))
  obtain ⟨c, hc⟩ := pr_exists_c (u := u) hβ0.le hβ1 (fun k hk => (hp k hk).le) hsum
    hy.monotoneOn
    (fun x hx => by
      have hx0 : -x ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (neg_pos.mpr (Set.mem_Iio.mp (hsub hx)))
      have := (hWcont (-x) hx0).comp (continuous_neg.continuousWithinAt (x := x))
        (fun z hz => Set.mem_Ioi.mpr (neg_pos.mpr (Set.mem_Iio.mp (hsub hz))))
      exact this.neg)
    (hum.mono hsub).monotoneOn
  refine ⟨c, fun j hj => (hc j hj).2, ?_⟩
  exact pr_Pvaut_pos hβ0 hβ1 hS hD huc hum hyD hy hp hsum
    (fun j hj => hsub (Set.Icc_subset_Icc le_rfl
      (hy.monotoneOn ⟨(mem_Ioc.mp hj).1, (mem_Ioc.mp hj).2⟩ ⟨by omega, le_rfl⟩
        (mem_Ioc.mp hj).2) (hc j hj).1)) (fun j hj => (hc j hj).2)

end LS.IncentivesInsurance
