/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchMatchingLotteries.MarkovChain
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The Lucas–Prescott island model: a single market

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §29.2.1, pp. 1208-1211,
and (29.7.20), p. 1244.

Productivity takes `m = n + 1` values `θ₀ ≤ ⋯ ≤ θₙ` (the book's `θ₁ < ⋯ < θ_m`, indexed from
`0`), with transition probabilities `π(i, j)` (rows summing to one) that are *persistent*: the
conditional c.d.f. `∑_{j ≤ k} π(i, j)` is decreasing in `i`. The continuation value in (29.2.3),
`βE[v(θ′, x)|θ]`, is evaluated at the *same* labour force `x`, so `x` enters only through
`f′(x)` and, for each `x`, (29.2.3) is a functional equation for `v(·, x) : Fin (n + 1) → ℝ`:
`v(θᵢ, x) = max{L, θᵢf′(x) + min{M, β∑ⱼπ(i, j)v(θⱼ, x)}}` with `L = M = βv_u`. The mobility-cost
version (29.7.20) has `L = βv_u − τ`, `M = βv_u`.

* `island_contracting`, `eq_29_2_3`: the right side is a `β`-contraction in the sup norm, so
  (29.2.3) has a unique solution.
* `island_fosd`, `island_persistent_mono`: persistence (first-order stochastic dominance of the
  rows) makes `i ↦ ∑ⱼπ(i, j)g(j)` increasing for increasing `g` (Abel summation, `island_abel`).
* `island_mono_theta`: the solution is nondecreasing in `θ`.
* `island_antitone_x`: the solution is nonincreasing in `x` (because `f′` is decreasing).
* `island_case_i`, `island_case_ii`: the two cases on p. 1210 that combine into (29.2.3).
* `island_thresholds`: if `x⁺(θ)` solves (29.2.4) and `x⁻(θ)` solves (29.2.5), then
  `x⁻(θ) < x⁺(θ)` (p. 1211).
* `eq_29_7_20`, `island_antitone_tau`: with a mobility cost `τ` the functional equation (29.7.20)
  still has a unique solution, and it is nonincreasing in `τ`.
-/


namespace LS.SearchMatchingLotteries

open Filter Topology

variable {n : ℕ}

/-- The right side of (29.2.3) (LS, p. 1210) at labour force `x`, with `fx = f′(x)`, lower
bound `L` (`= βv_u`) and cap `M` (`= βv_u`); (29.7.20) has `L = βv_u − τ`. -/
def islandT (π : ℕ → ℕ → ℝ) (θ : ℕ → ℝ) (fx L M β : ℝ) (v : Fin (n + 1) → ℝ) :
    Fin (n + 1) → ℝ :=
  fun i ↦ max L (θ i * fx + min M (β * ∑ j : Fin (n + 1), π i j * v j))

/-- The island operator is monotone in `v`. -/
theorem island_monotone {π : ℕ → ℕ → ℝ} (hπ0 : ∀ i j, 0 ≤ π i j) (θ : ℕ → ℝ) (fx L M : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) : Monotone (islandT (n := n) π θ fx L M β) := by
  intro v w hvw i
  refine max_le_max le_rfl (add_le_add le_rfl (min_le_min le_rfl ?_))
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (hvw j) (hπ0 i j)) hβ0

/-- The island operator is a `β`-contraction in the sup norm (LS, p. 1210). -/
theorem island_contracting {π : ℕ → ℕ → ℝ} (hπ0 : ∀ i j, 0 ≤ π i j)
    (hπ1 : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), π i j = 1) (θ : ℕ → ℝ) (fx L M : ℝ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ContractingWith β.toNNReal (islandT (n := n) π θ fx L M β) := by
  refine ⟨Real.toNNReal_lt_one.2 hβ1, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [Real.coe_toNNReal β hβ0]
  refine (dist_pi_le_iff (by positivity)).2 fun i ↦ ?_
  rw [Real.dist_eq]
  simp only [islandT]
  rw [max_comm L, max_comm L]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [add_sub_add_left_eq_sub]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← mul_sub, abs_mul, abs_of_nonneg hβ0,
    ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ hβ0
  calc |∑ j : Fin (n + 1), (π i j * v j - π i j * w j)|
        ≤ ∑ j : Fin (n + 1), |π i j * v j - π i j * w j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (n + 1), π i j * dist v w := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (hπ0 i j), ← Real.dist_eq]
        exact mul_le_mul_of_nonneg_left (dist_le_pi_dist v w j) (hπ0 i j)
    _ = dist v w := by rw [← Finset.sum_mul, hπ1 i, one_mul]

/-- LS, (29.2.3), p. 1210: "given a value for `v_u`, this functional equation has a unique
solution". Here for each labour force `x`, with `fx = f′(x)`, and for any bounds `L`, `M`. -/
theorem eq_29_2_3 {π : ℕ → ℕ → ℝ} (hπ0 : ∀ i j, 0 ≤ π i j)
    (hπ1 : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), π i j = 1) (θ : ℕ → ℝ) (fx L M : ℝ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) : ∃! v : Fin (n + 1) → ℝ, islandT π θ fx L M β v = v := by
  have hf := island_contracting hπ0 hπ1 θ fx L M hβ0 hβ1
  exact ⟨_, hf.fixedPoint_isFixedPt, fun v hv ↦ hf.fixedPoint_unique hv⟩

/-- A fixed point of a contraction lies in every closed invariant set that is nonempty. -/
theorem island_fixedPoint_mem {α : Type*} [MetricSpace α] [CompleteSpace α] {K : NNReal}
    {f : α → α} (hf : ContractingWith K f) {s : Set α} (hs : IsClosed s)
    (hmaps : ∀ v ∈ s, f v ∈ s) {v₀ : α} (hv₀ : v₀ ∈ s) {v : α} (hv : f v = v) : v ∈ s := by
  have : Nonempty α := ⟨v₀⟩
  rw [hf.fixedPoint_unique hv]
  have hiter : ∀ k, f^[k] v₀ ∈ s := by
    intro k
    induction k with
    | zero => exact hv₀
    | succ k ih => rw [Function.iterate_succ_apply']; exact hmaps _ ih
  exact hs.mem_of_tendsto (hf.tendsto_iterate_fixedPoint v₀) (Eventually.of_forall hiter)

/-- Fixed points of two contractions are ordered when the operators are: if `f₁ ≤ f₂`
pointwise and `f₁` is monotone, then `v₁ ≤ v₂`. -/
theorem island_le_of_le {K : NNReal} {f₁ f₂ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hf₁ : ContractingWith K f₁) (hmono : Monotone f₁) (hle : ∀ v, f₁ v ≤ f₂ v)
    {v₁ v₂ : Fin (n + 1) → ℝ} (h₁ : f₁ v₁ = v₁) (h₂ : f₂ v₂ = v₂) : v₁ ≤ v₂ := by
  refine island_fixedPoint_mem hf₁ (s := {w | w ≤ v₂}) (isClosed_le continuous_id
    continuous_const) (fun w hw ↦ ?_) (le_refl v₂) h₁
  exact (hmono hw).trans ((hle v₂).trans_eq h₂)

/-- Abel summation: `∑_{j ≤ n} p_j g_j = g_n ∑_{j ≤ n} p_j − ∑_{k < n} (∑_{j ≤ k} p_j)(g_{k+1} −
g_k)`. -/
theorem island_abel (p g : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), p j * g j = g n * ∑ j ∈ Finset.range (n + 1), p j -
      ∑ k ∈ Finset.range n, (∑ j ∈ Finset.range (k + 1), p j) * (g (k + 1) - g k) := by
  induction n with
  | zero => simp [mul_comm]
  | succ n ih =>
      rw [Finset.sum_range_succ (fun j ↦ p j * g j) (n + 1), ih,
        Finset.sum_range_succ (fun j ↦ p j) (n + 1),
        Finset.sum_range_succ (fun k ↦ (∑ j ∈ Finset.range (k + 1), p j) * (g (k + 1) - g k)) n]
      ring

/-- First-order stochastic dominance (ℕ-indexed): if `q`'s c.d.f. lies below `p`'s and the
totals agree, then `∑ p g ≤ ∑ q g` for every increasing `g`. -/
theorem island_fosd (p q g : ℕ → ℝ) (n : ℕ) (hg : ∀ k < n, g k ≤ g (k + 1))
    (hS : ∀ k < n, ∑ j ∈ Finset.range (k + 1), q j ≤ ∑ j ∈ Finset.range (k + 1), p j)
    (htot : ∑ j ∈ Finset.range (n + 1), p j = ∑ j ∈ Finset.range (n + 1), q j) :
    ∑ j ∈ Finset.range (n + 1), p j * g j ≤ ∑ j ∈ Finset.range (n + 1), q j * g j := by
  rw [island_abel p g n, island_abel q g n, htot]
  have : ∑ k ∈ Finset.range n, (∑ j ∈ Finset.range (k + 1), q j) * (g (k + 1) - g k) ≤
      ∑ k ∈ Finset.range n, (∑ j ∈ Finset.range (k + 1), p j) * (g (k + 1) - g k) :=
    Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hS k (Finset.mem_range.1 hk))
      (sub_nonneg.2 (hg k (Finset.mem_range.1 hk)))
  linarith

/-- The book's persistence assumption (LS, p. 1208): `Prob(θ′ ≤ θ_k | θ) = ∑_{j ≤ k} π(θ, θⱼ)`
is decreasing in `θ`. -/
def IslandPersistent (n : ℕ) (π : ℕ → ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ i i' : Fin (n + 1), i ≤ i' →
    ∑ j ∈ Finset.range (k + 1), π i' j ≤ ∑ j ∈ Finset.range (k + 1), π i j

/-- Persistence makes the conditional expectation of an increasing function increasing in the
current state. -/
theorem island_persistent_mono {π : ℕ → ℕ → ℝ} (hπ1 : ∀ i : Fin (n + 1),
    ∑ j : Fin (n + 1), π i j = 1) (hpers : IslandPersistent n π) {v : Fin (n + 1) → ℝ}
    (hv : Monotone v) : Monotone fun i : Fin (n + 1) ↦ ∑ j : Fin (n + 1), π i j * v j := by
  intro i i' hii'
  set g : ℕ → ℝ := fun l ↦ if h : l < n + 1 then v ⟨l, h⟩ else 0 with hg
  have hconv : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), π i j * v j =
      ∑ l ∈ Finset.range (n + 1), π i l * g l := by
    intro i
    rw [← Fin.sum_univ_eq_sum_range (fun l ↦ π i l * g l) (n + 1)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hg, j.isLt, ↓reduceDIte, Fin.eta]
  have htot : ∀ i : Fin (n + 1), ∑ l ∈ Finset.range (n + 1), π i l = 1 := by
    intro i
    rw [← Fin.sum_univ_eq_sum_range (fun l ↦ π i l) (n + 1)]
    exact hπ1 i
  simp only
  rw [hconv i, hconv i']
  refine island_fosd (fun l ↦ π i l) (fun l ↦ π i' l) g n (fun k hk ↦ ?_)
    (fun k _ ↦ hpers k i i' hii') (by rw [htot i, htot i'])
  have h1 : k < n + 1 := by omega
  have h2 : k + 1 < n + 1 := by omega
  simp only [hg, h1, h2, ↓reduceDIte]
  exact hv (Fin.mk_le_mk.2 (Nat.le_succ k))

/-- LS, p. 1210: the solution of (29.2.3) is **nondecreasing in `θ`**, under persistence, for
nondecreasing `θ` and `f′(x) ≥ 0`. -/
theorem island_mono_theta {π : ℕ → ℕ → ℝ} (hπ0 : ∀ i j, 0 ≤ π i j)
    (hπ1 : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), π i j = 1) (hpers : IslandPersistent n π)
    {θ : ℕ → ℝ} (hθ : ∀ i i' : Fin (n + 1), i ≤ i' → θ i ≤ θ i') {fx : ℝ} (hfx : 0 ≤ fx)
    (L M : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {v : Fin (n + 1) → ℝ}
    (hv : islandT π θ fx L M β v = v) : Monotone v := by
  refine island_fixedPoint_mem (island_contracting hπ0 hπ1 θ fx L M hβ0 hβ1)
    (s := {w | Monotone w}) ?_ (fun w hw ↦ ?_) (monotone_const (c := (0 : ℝ))) hv
  · have : {w : Fin (n + 1) → ℝ | Monotone w} =
        ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {w | w i ≤ w j} := by
      ext w; simp [Monotone]
    rw [this]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply i) (continuous_apply j)
  · intro i i' hii'
    have hE := island_persistent_mono hπ1 hpers hw hii'
    simp only at hE
    simp only [islandT]
    refine max_le_max le_rfl (add_le_add (mul_le_mul_of_nonneg_right (hθ i i' hii') hfx)
      (min_le_min le_rfl (mul_le_mul_of_nonneg_left hE hβ0)))

/-- LS, p. 1210: the solution of (29.2.3) is **nonincreasing in `x`**: if `x ≤ x′` then
`f′(x′) ≤ f′(x)` and `v(·, x′) ≤ v(·, x)`, for nonnegative productivities. -/
theorem island_antitone_x {π : ℕ → ℕ → ℝ} (hπ0 : ∀ i j, 0 ≤ π i j)
    (hπ1 : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), π i j = 1) {θ : ℕ → ℝ}
    (hθ0 : ∀ i : Fin (n + 1), 0 ≤ θ i) {fp : ℝ → ℝ} (hfp : Antitone fp) (L M : ℝ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {x x' : ℝ} (hxx' : x ≤ x') {v v' : Fin (n + 1) → ℝ}
    (hv : islandT π θ (fp x) L M β v = v) (hv' : islandT π θ (fp x') L M β v' = v') :
    v' ≤ v := by
  refine island_le_of_le (island_contracting hπ0 hπ1 θ (fp x') L M hβ0 hβ1)
    (island_monotone hπ0 θ (fp x') L M hβ0) (fun w i ↦ ?_) hv' hv
  exact max_le_max le_rfl (add_le_add (mul_le_mul_of_nonneg_left (hfp hxx') (hθ0 i)) le_rfl)

/-- LS, p. 1210, case i: if `E[v(θ′, x)|θ] ≥ v_u`, then (29.2.3) reads
`v(θ, x) = θf′(x) + βv_u`. -/
theorem island_case_i (π : ℕ → ℕ → ℝ) (θ : ℕ → ℝ) {fx β vu : ℝ} (hβ0 : 0 ≤ β)
    (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (hθ : 0 ≤ θ i * fx)
    (hE : vu ≤ ∑ j : Fin (n + 1), π i j * v j) :
    islandT π θ fx (β * vu) (β * vu) β v i = θ i * fx + β * vu := by
  simp only [islandT]
  rw [min_eq_left (mul_le_mul_of_nonneg_left hE hβ0), max_eq_right (by linarith)]

/-- LS, p. 1210, case ii: if `E[v(θ′, x)|θ] ≤ v_u`, then (29.2.3) reads
`v(θ, x) = max{βv_u, θf′(x) + βE[v(θ′, x)|θ]}`, and `θf′(x) + βE[v(θ′, x)|θ] ≤ θf′(x) + βv_u`. -/
theorem island_case_ii (π : ℕ → ℕ → ℝ) (θ : ℕ → ℝ) {fx β vu : ℝ} (hβ0 : 0 ≤ β)
    (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (hE : ∑ j : Fin (n + 1), π i j * v j ≤ vu) :
    islandT π θ fx (β * vu) (β * vu) β v i =
        max (β * vu) (θ i * fx + β * ∑ j : Fin (n + 1), π i j * v j) ∧
      θ i * fx + β * ∑ j : Fin (n + 1), π i j * v j ≤ θ i * fx + β * vu := by
  have h := mul_le_mul_of_nonneg_left hE hβ0
  refine ⟨?_, by linarith⟩
  simp only [islandT]
  rw [min_eq_right h]

/-- LS, (29.2.4)-(29.2.5), p. 1211: "it can be seen that `x⁻(θ) < x⁺(θ)`". Let `v(·, x)` solve
(29.2.3) for every `x > 0`, with `f′ > 0` decreasing and `θ > 0`. If `x⁺` solves (29.2.4),
`θf′(x⁺) + βE[v(θ′, x⁺)|θ] = βv_u`, and `x⁻` solves (29.2.5), `E[v(θ′, x⁻)|θ] = v_u`, then
`x⁻ < x⁺`. -/
theorem island_thresholds {π : ℕ → ℕ → ℝ} (hπ0 : ∀ i j, 0 ≤ π i j)
    (hπ1 : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), π i j = 1) {θ : ℕ → ℝ}
    (hθ0 : ∀ i : Fin (n + 1), 0 ≤ θ i) {fp : ℝ → ℝ} (hfp : Antitone fp) (hfp0 : ∀ x, 0 < fp x)
    {β vu : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (V : ℝ → Fin (n + 1) → ℝ)
    (hV : ∀ x, islandT π θ (fp x) (β * vu) (β * vu) β (V x) = V x) (i : Fin (n + 1))
    (hθi : 0 < θ i) {xm xp : ℝ}
    (h4 : θ i * fp xp + β * ∑ j : Fin (n + 1), π i j * V xp j = β * vu)
    (h5 : ∑ j : Fin (n + 1), π i j * V xm j = vu) : xm < xp := by
  by_contra hcon
  have hle : xp ≤ xm := not_lt.1 hcon
  have hV' := island_antitone_x hπ0 hπ1 hθ0 hfp (β * vu) (β * vu) hβ0.le hβ1 hle (hV xp) (hV xm)
  have hE : ∑ j : Fin (n + 1), π i j * V xm j ≤ ∑ j : Fin (n + 1), π i j * V xp j :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hV' j) (hπ0 i j)
  have := mul_pos hθi (hfp0 xp)
  nlinarith

/-- LS, (29.7.20), p. 1244: with a mobility cost `τ`, `v(θ, x) = max{βv_u − τ, θf′(x) +
min{βv_u, βE[v(θ′, x)|θ]}}` has a unique solution. -/
theorem eq_29_7_20 {π : ℕ → ℕ → ℝ} (hπ0 : ∀ i j, 0 ≤ π i j)
    (hπ1 : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), π i j = 1) (θ : ℕ → ℝ) (fx vu τ : ℝ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃! v : Fin (n + 1) → ℝ, islandT π θ fx (β * vu - τ) (β * vu) β v = v :=
  eq_29_2_3 hπ0 hπ1 θ fx _ _ hβ0 hβ1

/-- LS, p. 1244: the value (29.7.20) is nonincreasing in the mobility cost `τ`; `τ = 0` is
(29.2.3). -/
theorem island_antitone_tau {π : ℕ → ℕ → ℝ} (hπ0 : ∀ i j, 0 ≤ π i j)
    (hπ1 : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), π i j = 1) (θ : ℕ → ℝ) (fx vu : ℝ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {τ τ' : ℝ} (hττ' : τ ≤ τ') {v v' : Fin (n + 1) → ℝ}
    (hv : islandT π θ fx (β * vu - τ) (β * vu) β v = v)
    (hv' : islandT π θ fx (β * vu - τ') (β * vu) β v' = v') : v' ≤ v := by
  refine island_le_of_le (island_contracting hπ0 hπ1 θ fx _ _ hβ0 hβ1)
    (island_monotone hπ0 θ fx _ _ hβ0) (fun w i ↦ ?_) hv' hv
  exact max_le_max (by linarith) le_rfl

end LS.SearchMatchingLotteries
