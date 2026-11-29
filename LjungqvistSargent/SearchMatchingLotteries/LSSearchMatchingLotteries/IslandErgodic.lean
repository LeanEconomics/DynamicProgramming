/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchMatchingLotteries.Island

/-!
# The island economy: labour-force dynamics and the stationary distribution

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §29.2.1-29.2.2,
pp. 1210-1212.

Given thresholds `x⁻(θᵢ) ≤ x⁺(θᵢ)` (the solutions of (29.2.5) and (29.2.4)), nondecreasing in
`θ`, next period's labour force of a market `(θᵢ, x)` is `x′ = max{x⁻(θᵢ), min{x⁺(θᵢ), x}}`
(`islandNext`): cases 1-3 on pp. 1210-1211 (`island_case_1`, `island_case_2`,
`island_case_3`).

* With reallocation, `x⁺(θ₀) ≤ x⁻(θₙ)`: the interval `[x⁺(θ₀), x⁻(θₙ)]` is absorbing, the least
  productive shock sends any `x ≥ x⁺(θ₀)` to `x⁺(θ₀)` and the most productive any `x ≤ x⁻(θₙ)` to
  `x⁻(θₙ)` (`island_next_mem`, `island_next_low`, `island_next_high`). The book's ergodic set
  `X` (`islandX`) is invariant (`island_X_invariant`), the kernel `Γ` (`islandGamma`) is
  stochastic on `Fin (n + 1) × X` (`island_gamma_stochastic`), and since `π > 0`, `Γ²` has a
  Doeblin column at `(θ₀, x⁺(θ₀))` (`island_gamma_doeblin`). Hence the stationary distribution
  `Ψ(θ, x; v_u)` exists and is unique (`island_stationary_unique`).
* Without reallocation, `x⁻(θₙ) < x⁺(θ₁)`: every `x ∈ [x⁻(θₙ), x⁺(θ₀)]` is a fixed labour force
  (`island_no_realloc_fixed`), each gives a stationary distribution, and these differ
  (`island_no_realloc_nonunique`): the exception in the book's uniqueness claim.
-/

namespace LS.SearchMatchingLotteries

variable {n : ℕ}

/-- Next period's labour force of a market `(θᵢ, x)` (LS, pp. 1210-1211):
`x′ = max{x⁻(θᵢ), min{x⁺(θᵢ), x}}`. -/
def islandNext (xm xp : ℕ → ℝ) (i : ℕ) (x : ℝ) : ℝ := max (xm i) (min (xp i) x)

/-- LS, p. 1210, case 1: some agents leave, `x′ = x⁺(θ)` when `x ≥ x⁺(θ)`. -/
theorem island_case_1 {xm xp : ℕ → ℝ} {i : ℕ} {x : ℝ} (hmp : xm i ≤ xp i) (hx : xp i ≤ x) :
    islandNext xm xp i x = xp i := by
  simp only [islandNext]
  rw [min_eq_left hx, max_eq_right hmp]

/-- LS, p. 1211, case 2: workers arrive, `x′ = x⁻(θ)` when `x ≤ x⁻(θ)`. -/
theorem island_case_2 {xm xp : ℕ → ℝ} {i : ℕ} {x : ℝ} (hx : x ≤ xm i) :
    islandNext xm xp i x = xm i := by
  simp only [islandNext]
  exact max_eq_left ((min_le_right _ _).trans hx)

/-- LS, p. 1211, case 3: nobody moves, `x′ = x` when `x⁻(θ) ≤ x ≤ x⁺(θ)`. -/
theorem island_case_3 {xm xp : ℕ → ℝ} {i : ℕ} {x : ℝ} (h1 : xm i ≤ x) (h2 : x ≤ xp i) :
    islandNext xm xp i x = x := by
  simp only [islandNext]
  rw [min_eq_right h2, max_eq_right h1]

/-- LS, p. 1211: the interval `[x⁺(θ₀), x⁻(θₙ)]` is absorbing when the thresholds are
nondecreasing in `θ`. -/
theorem island_next_mem {xm xp : ℕ → ℝ} (hm : ∀ i : Fin (n + 1), xm i ≤ xm n)
    (hp : ∀ i : Fin (n + 1), xp 0 ≤ xp i) {x : ℝ} (hx0 : xp 0 ≤ x) (hx1 : x ≤ xm n)
    (i : Fin (n + 1)) : xp 0 ≤ islandNext xm xp i x ∧ islandNext xm xp i x ≤ xm n := by
  simp only [islandNext]
  exact ⟨le_max_of_le_right (le_min (hp i) hx0), max_le (hm i) ((min_le_right _ _).trans hx1)⟩

/-- LS, p. 1211: a market with `x ≥ x⁺(θ₀)` that draws the least advantageous shock `θ₀` has
next period's labour force `x⁺(θ₀)`. -/
theorem island_next_low {xm xp : ℕ → ℝ} (hmp : xm 0 ≤ xp 0) {x : ℝ} (hx : xp 0 ≤ x) :
    islandNext xm xp 0 x = xp 0 :=
  island_case_1 hmp hx

/-- LS, p. 1211: a market with `x ≤ x⁻(θₙ)` that draws the most advantageous shock `θₙ` has next
period's labour force `x⁻(θₙ)`. -/
theorem island_next_high {xm xp : ℕ → ℝ} {x : ℝ} (hx : x ≤ xm n) :
    islandNext xm xp n x = xm n :=
  island_case_2 hx

/-- The ergodic set of labour forces (LS, p. 1211), in the case with reallocation:
`X = {x⁻(θᵢ), x⁺(θᵢ)}ᵢ ∩ [x⁺(θ₀), x⁻(θₙ)]`. -/
noncomputable def islandX (n : ℕ) (xm xp : ℕ → ℝ) : Finset ℝ :=
  ((Finset.univ : Finset (Fin (n + 1))).image (fun i : Fin (n + 1) ↦ xm i) ∪
    (Finset.univ : Finset (Fin (n + 1))).image (fun i : Fin (n + 1) ↦ xp i)).filter
      (fun x ↦ xp 0 ≤ x ∧ x ≤ xm n)

/-- The set `X` is invariant under the labour-force dynamics (LS, p. 1211). -/
theorem island_X_invariant {xm xp : ℕ → ℝ} (hm : ∀ i : Fin (n + 1), xm i ≤ xm n)
    (hp : ∀ i : Fin (n + 1), xp 0 ≤ xp i) (hmp : ∀ i : Fin (n + 1), xm i ≤ xp i) {x : ℝ}
    (hx : x ∈ islandX n xm xp) (i : Fin (n + 1)) : islandNext xm xp i x ∈ islandX n xm xp := by
  simp only [islandX, Finset.mem_filter] at hx ⊢
  refine ⟨?_, island_next_mem hm hp hx.2.1 hx.2.2 i⟩
  rcases le_or_gt (xp i) x with h | h
  · rw [island_case_1 (hmp i) h]
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
  · rcases le_or_gt x (xm i) with h' | h'
    · rw [island_case_2 h']
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
    · rw [island_case_3 h'.le h.le]
      exact hx.1

/-- `x⁺(θ₀) ∈ X` in the case with reallocation. -/
theorem island_xp0_mem {xm xp : ℕ → ℝ} (hre : xp 0 ≤ xm n) : xp 0 ∈ islandX n xm xp := by
  simp only [islandX, Finset.mem_filter]
  refine ⟨Finset.mem_union_right _ (Finset.mem_image.2 ⟨0, Finset.mem_univ _, ?_⟩), le_rfl, hre⟩
  simp

/-- The transition kernel of a market (LS, p. 1212):
`Γ(θ′, x′ | θ, x) = π(θ, θ′) · I(x′ = next labour force of (θ, x))`, on `Fin (n + 1) × X`. -/
noncomputable def islandGamma (n : ℕ) (π : ℕ → ℕ → ℝ) (xm xp : ℕ → ℝ) :
    (Fin (n + 1) × islandX n xm xp) → (Fin (n + 1) × islandX n xm xp) → ℝ :=
  fun s t ↦ π s.1 t.1 * if (t.2 : ℝ) = islandNext xm xp s.1 s.2 then 1 else 0

/-- `Γ` is a stochastic matrix on `Fin (n + 1) × X` (LS, p. 1212). -/
theorem island_gamma_stochastic {π : ℕ → ℕ → ℝ} (hπ0 : ∀ i j, 0 ≤ π i j)
    (hπ1 : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), π i j = 1) {xm xp : ℕ → ℝ}
    (hm : ∀ i : Fin (n + 1), xm i ≤ xm n) (hp : ∀ i : Fin (n + 1), xp 0 ≤ xp i)
    (hmp : ∀ i : Fin (n + 1), xm i ≤ xp i) : McStochastic (islandGamma n π xm xp) := by
  classical
  refine ⟨fun s t ↦ mul_nonneg (hπ0 _ _) (by split_ifs <;> norm_num), fun s ↦ ?_⟩
  simp only [islandGamma, Fintype.sum_prod_type]
  have hone : ∀ c ∈ islandX n xm xp,
      ∑ y : islandX n xm xp, (if (y : ℝ) = c then (1 : ℝ) else 0) = 1 := by
    intro c hc
    rw [Finset.sum_coe_sort (islandX n xm xp) (fun y ↦ if y = c then (1 : ℝ) else 0),
      Finset.sum_ite_eq']
    simp [hc]
  calc ∑ j : Fin (n + 1), ∑ y : islandX n xm xp,
        π s.1 j * (if (y : ℝ) = islandNext xm xp s.1 s.2 then 1 else 0)
      = ∑ j : Fin (n + 1), π s.1 j * ∑ y : islandX n xm xp,
          (if (y : ℝ) = islandNext xm xp s.1 s.2 then 1 else 0) := by
        simp_rw [Finset.mul_sum]
    _ = 1 := by
        rw [hone _ (island_X_invariant hm hp hmp s.2.2 s.1)]
        simpa using hπ1 s.1

/-- `Γ²` has a Doeblin column at `(θ₀, x⁺(θ₀))` (LS, p. 1211: every market reaches `x⁺(θ₀)`
after two draws of `θ₀`). -/
theorem island_gamma_doeblin {π : ℕ → ℕ → ℝ} (hπ0 : ∀ i j, 0 ≤ π i j) {xm xp : ℕ → ℝ}
    (hm : ∀ i : Fin (n + 1), xm i ≤ xm n) (hp : ∀ i : Fin (n + 1), xp 0 ≤ xp i)
    (hmp : ∀ i : Fin (n + 1), xm i ≤ xp i) (hre : xp 0 ≤ xm n) {δ : ℝ}
    (hδ : ∀ i : Fin (n + 1), δ ≤ π i 0 * π 0 0) (s : Fin (n + 1) × islandX n xm xp) :
    δ ≤ mcSq (islandGamma n π xm xp) s (0, ⟨xp 0, island_xp0_mem hre⟩) := by
  classical
  set r₀ : Fin (n + 1) × islandX n xm xp :=
    (0, ⟨islandNext xm xp s.1 s.2, island_X_invariant hm hp hmp s.2.2 s.1⟩) with hr₀
  have hx : xp 0 ≤ islandNext xm xp s.1 s.2 := by
    have := s.2.2
    simp only [islandX, Finset.mem_filter] at this
    exact (island_next_mem hm hp this.2.1 this.2.2 s.1).1
  have hterm : islandGamma n π xm xp s r₀ *
      islandGamma n π xm xp r₀ (0, ⟨xp 0, island_xp0_mem hre⟩) = π s.1 0 * π 0 0 := by
    simp only [islandGamma, hr₀, ↓reduceIte, mul_one, Fin.val_zero]
    rw [island_next_low (hmp 0) hx]
    simp
  refine (hδ s.1).trans (le_of_eq_of_le hterm.symm ?_)
  exact Finset.single_le_sum (f := fun r ↦ islandGamma n π xm xp s r *
      islandGamma n π xm xp r (0, ⟨xp 0, island_xp0_mem hre⟩))
    (fun r _ ↦ mul_nonneg (mul_nonneg (hπ0 _ _) (by split_ifs <;> norm_num))
      (mul_nonneg (hπ0 _ _) (by split_ifs <;> norm_num))) (Finset.mem_univ r₀)

/-- LS, p. 1212: in the case with reallocation, `x⁺(θ₀) ≤ x⁻(θₙ)`, and with strictly positive
transition probabilities, the labour-force process has a **unique stationary distribution**
`Ψ(θ, x; v_u)` on `Fin (n + 1) × X`. -/
theorem island_stationary_unique {π : ℕ → ℕ → ℝ} (hπpos : ∀ i j, 0 < π i j)
    (hπ1 : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), π i j = 1) {xm xp : ℕ → ℝ}
    (hm : ∀ i : Fin (n + 1), xm i ≤ xm n) (hp : ∀ i : Fin (n + 1), xp 0 ≤ xp i)
    (hmp : ∀ i : Fin (n + 1), xm i ≤ xp i) (hre : xp 0 ≤ xm n) :
    ∃! Ψ, McStationary (islandGamma n π xm xp) Ψ := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (n + 1)))
    (fun i ↦ π i 0) Finset.univ_nonempty
  have hπ0 : ∀ i j, 0 ≤ π i j := fun i j ↦ (hπpos i j).le
  refine mc_twoStep_existsUnique (island_gamma_stochastic hπ0 hπ1 hm hp hmp)
    (δ := π i₀ 0 * π 0 0) (mul_pos (hπpos _ _) (hπpos _ _))
    (island_gamma_doeblin hπ0 hm hp hmp hre fun i ↦ ?_)
  exact mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (hπ0 _ _)

/-- LS, p. 1211: without reallocation, every labour force in `[x⁻(θₙ), x⁺(θ₀)]` stays put. -/
theorem island_no_realloc_fixed {xm xp : ℕ → ℝ} (hm : ∀ i : Fin (n + 1), xm i ≤ xm n)
    (hp : ∀ i : Fin (n + 1), xp 0 ≤ xp i) {x : ℝ} (hx0 : xm n ≤ x) (hx1 : x ≤ xp 0)
    (i : Fin (n + 1)) : islandNext xm xp i x = x :=
  island_case_3 ((hm i).trans hx0) (hx1.trans (hp i))

/-- LS, p. 1212, the exception "when the stationary equilibrium involves no reallocation of
labor": if `x⁻(θₙ) < x⁺(θ₀)`, the shock chain `π` has a stationary distribution `ρ`, and for every
`x ∈ [x⁻(θₙ), x⁺(θ₀)]` the distribution `ρ ⊗ δₓ` is stationary for `Γ`; two such are distinct,
so the stationary distribution is not unique. -/
theorem island_no_realloc_nonunique {π : ℕ → ℕ → ℝ} (hπpos : ∀ i j, 0 < π i j)
    (hπ1 : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), π i j = 1) {xm xp : ℕ → ℝ}
    (hm : ∀ i : Fin (n + 1), xm i ≤ xm n) (hp : ∀ i : Fin (n + 1), xp 0 ≤ xp i)
    (hno : xm n < xp 0) :
    ∃ ρ : Fin (n + 1) → ℝ, McStationary (fun i j : Fin (n + 1) ↦ π i j) ρ ∧
      (∀ x, xm n ≤ x → x ≤ xp 0 → ∀ (j : Fin (n + 1)) (y : ℝ),
        ∑ i : Fin (n + 1), ρ i * (π i j * if y = islandNext xm xp i x then 1 else 0) =
          ρ j * if y = x then 1 else 0) ∧
      (fun p : Fin (n + 1) × ℝ ↦ ρ p.1 * if p.2 = xm n then (1 : ℝ) else 0) ≠
        (fun p : Fin (n + 1) × ℝ ↦ ρ p.1 * if p.2 = xp 0 then (1 : ℝ) else 0) := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (n + 1)))
    (fun i ↦ π i 0) Finset.univ_nonempty
  obtain ⟨ρ, hρ, -⟩ := mc_doeblin_existsUnique (Q := fun i j : Fin (n + 1) ↦ π i j)
    ⟨fun i j ↦ (hπpos i j).le, hπ1⟩ (t₀ := 0) (hπpos i₀ 0)
    (fun i ↦ by simpa using hi₀ i (Finset.mem_univ i))
  refine ⟨ρ, hρ, fun x hx0 hx1 j y ↦ ?_, fun h ↦ ?_⟩
  · simp_rw [island_no_realloc_fixed hm hp hx0 hx1, ← mul_assoc, ← Finset.sum_mul]
    have := congrFun hρ.2.2 j
    simp only [mcPush] at this
    rw [this]
  · obtain ⟨j, hj⟩ : ∃ j, ρ j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have := hρ.2.1
      simp [hcon] at this
    have := congrFun h (j, xm n)
    simp only [↓reduceIte, mul_one, hno.ne, mul_zero] at this
    exact hj this

end LS.SearchMatchingLotteries
