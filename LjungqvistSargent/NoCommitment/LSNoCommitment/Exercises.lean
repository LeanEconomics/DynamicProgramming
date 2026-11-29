/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSNoCommitment.TwoState
import LSNoCommitment.Decentralization
import LSNoCommitment.Bellman
import LSIncentivesInsurance.Lagrangian
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Exercises 22.1–22.5

LS, pp. 980–985: the analytic parts of the five exercises.

* **22.1** (Lagrangian, two-sided): the two autarky values, which need not be equal
  (`exercise_22_1_a`, `exercise_22_1_a_unequal`); the Marcet–Marimon rewriting with two cumulative
  multipliers, reusing Chapter 21's Abel summation `LS.IncentivesInsurance.eq_21_4_3_finite`
  (`exercise_22_1_b`); the characterisation `u'(c₁)/u'(c₂) = (φ₂ + M₂)/(φ₁ + M₁)` with consumption
  constant unless a constraint binds, rising when type 1's binds and falling when type 2's binds
  (`exercise_22_1_ratio_strictAnti`, `exercise_22_1_c`).
* **22.2** (Dixit–Grossman–Gul): the autarky values are the unique solution of their Bellman
  equation (`exercise_22_2_autarky_unique`), and the recursive contract's Bellman operator
  `dggT` is monotone (`exercise_22_2_mono`).
* **22.3** (quadratic utility): the participation constraint of the memoryless contract is
  `τ(6β − 4 − τ) ≥ 0` (`exercise_22_3_pc`), so at `β = .8` the optimal transfer is `τ = .8`
  (`exercise_22_3_a`); history dependence does not change the symmetric stationary contract
  (`exercise_22_3_b`); full insurance for `β ≥ 5/6`, autarky for `β ≤ 2/3`
  (`exercise_22_3_c_full`, `exercise_22_3_c_autarky`).
* **22.4** (Kehoe–Levine without risk): the value of a 2-periodic stream (`exercise_22_4_periodic`),
  the autarky values (`exercise_22_4_a`), the competitive equilibrium `c₁ = 19/18`, `c₂ = 17/18`
  (`exercise_22_4_b`), its values (`exercise_22_4_c`), its failure of self-enforcement at odd dates
  and **not** at even dates (`exercise_22_4_d`, `exercise_22_4_d_even_false`), the periodic
  efficient  allocation `č = 125/107` (`exercise_22_4_f`, `exercise_22_4_f_iff`), the interest rates
  `5/4 > 676/605` (`exercise_22_4_g`), and the threshold `β = 11/13` (`exercise_22_4_h`).
* **22.5** (the kink): `c = ½` (`exercise_22_5_a`), `R = β⁻¹` (`exercise_22_5_b`), the autarky value
  (`exercise_22_5_c`), the first-best criterion (`exercise_22_5_e`), and `R < β⁻¹` with the
  constraints binding (`exercise_22_5_i`); parts (d), (f), (g), (h) are `twT`/`eq_22_7_w`,
  `eq_22_10_1`, `eq_22_10_2` and `sy_degenerate_two`/`sy_flat`.
-/

namespace LS.NoCommitment

open Finset

/-! ### Exercise 22.1 -/

/-- LS, Exercise 22.1(a), p. 980: the ex ante autarky values of the two types are
`Σ_s Π_s u(y_s)/(1 − β)` and `Σ_s Π_s u(1 − y_s)/(1 − β)`, the expected discounted utilities of
their endowment streams. -/
theorem exercise_22_1_a {S : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (p y : Fin S → ℝ)
    (u : ℝ → ℝ) :
    ∑' t : ℕ, β ^ t * ∑ s, p s * u (y s) = vaut β p y u ∧
      ∑' t : ℕ, β ^ t * ∑ s, p s * u (1 - y s) = vaut β p (fun s => 1 - y s) u :=
  ⟨env_vaut_tsum hβ0 hβ1 p y u, env_vaut_tsum hβ0 hβ1 p (fun s => 1 - y s) u⟩

/-- LS, Exercise 22.1(a), p. 980, "these need not be equal": with the single state `y = 1` the
two autarky values differ by `[u(1) − u(0)]/(1 − β) > 0`. -/
theorem exercise_22_1_a_unequal {β : ℝ} (hβ1 : β < 1) {u : ℝ → ℝ} (hu : u 0 < u 1) :
    vaut β (fun _ : Fin 1 => 1) (fun _ => 1 - 1) u <
      vaut β (fun _ : Fin 1 => 1) (fun _ => 1) u := by
  unfold vaut
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, sub_self]
  exact div_lt_div_of_pos_right hu (by linarith)

/-- LS, Exercise 22.1(b), p. 980: over a horizon `T`, the Lagrangian with Pareto weights `φ₁, φ₂`
and multipliers `α₁, α₂` on the two households' participation constraints equals
`Σ_s β^s [(φ₁ + M₁ₛ) x₁ₛ + (φ₂ + M₂ₛ) x₂ₛ − M₁ₛ K₁ₛ − M₂ₛ K₂ₛ]`, with cumulative multipliers
`Mᵢₛ = Σ_{t ≤ s} αᵢₜ` (Chapter 21's Abel summation applied to each household). -/
theorem exercise_22_1_b (β φ₁ φ₂ : ℝ) (α₁ α₂ x₁ x₂ K₁ K₂ : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range T, β ^ t * (φ₁ * x₁ t + φ₂ * x₂ t) +
        ∑ t ∈ range T, α₁ t * ∑ s ∈ Ico t T, β ^ s * (x₁ s - K₁ s) +
        ∑ t ∈ range T, α₂ t * ∑ s ∈ Ico t T, β ^ s * (x₂ s - K₂ s) =
      ∑ s ∈ range T, β ^ s * ((φ₁ + Miao.RecursiveContracts.lc_cumMult α₁ s) * x₁ s +
        (φ₂ + Miao.RecursiveContracts.lc_cumMult α₂ s) * x₂ s -
        Miao.RecursiveContracts.lc_cumMult α₁ s * K₁ s -
        Miao.RecursiveContracts.lc_cumMult α₂ s * K₂ s) := by
  rw [LS.IncentivesInsurance.eq_21_4_3_finite β α₁ (fun s => x₁ s - K₁ s) T,
    LS.IncentivesInsurance.eq_21_4_3_finite β α₂ (fun s => x₂ s - K₂ s) T,
    ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by ring

/-- The ratio `u'(c)/u'(1 − c)` is strictly decreasing on `(0, 1)` for strictly concave `u`. -/
theorem exercise_22_1_ratio_strictAnti {du : ℝ → ℝ} (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < du x)
    (hanti : StrictAntiOn du (Set.Ioo 0 1)) :
    StrictAntiOn (fun c => du c / du (1 - c)) (Set.Ioo 0 1) := by
  intro c hc c' hc' hcc
  have m1 : 1 - c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have m2 : 1 - c' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hc'.2], by linarith [hc'.1]⟩
  have h1 : du (1 - c) < du (1 - c') := hanti m2 m1 (by linarith)
  have h2 : du c' < du c := hanti hc hc' hcc
  have p1 := hpos c hc
  have p2 := hpos c' hc'
  have p3 := hpos _ m1
  have p4 := hpos _ m2
  simp only
  rw [div_lt_div_iff₀ p4 p3]
  nlinarith

/-- LS, Exercise 22.1(c), p. 980: the first-order condition
`(φ₁ + M₁ₜ) u'(c₁ₜ) = (φ₂ + M₂ₜ) u'(c₂ₜ)` with `c₂ = 1 − c₁` gives
`u'(c₁)/u'(c₂) = (φ₂ + M₂)/(φ₁ + M₁)`; consumption stays constant unless a participation constraint
binds, rises when type 1's binds and falls when type 2's binds. -/
theorem exercise_22_1_c {du : ℝ → ℝ} (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < du x)
    (hanti : StrictAntiOn du (Set.Ioo 0 1)) {φ₁ φ₂ : ℝ} (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂)
    {α₁ α₂ c : ℕ → ℝ} (h₁ : ∀ t, 0 ≤ α₁ t) (h₂ : ∀ t, 0 ≤ α₂ t)
    (hc : ∀ t, c t ∈ Set.Ioo (0 : ℝ) 1)
    (hfoc : ∀ t, (φ₁ + Miao.RecursiveContracts.lc_cumMult α₁ t) * du (c t) =
      (φ₂ + Miao.RecursiveContracts.lc_cumMult α₂ t) * du (1 - c t)) (t : ℕ) :
    du (c t) / du (1 - c t) = (φ₂ + Miao.RecursiveContracts.lc_cumMult α₂ t) /
        (φ₁ + Miao.RecursiveContracts.lc_cumMult α₁ t) ∧
      (α₁ (t + 1) = 0 → α₂ (t + 1) = 0 → c (t + 1) = c t) ∧
      (0 < α₁ (t + 1) → α₂ (t + 1) = 0 → c t < c (t + 1)) ∧
      (α₁ (t + 1) = 0 → 0 < α₂ (t + 1) → c (t + 1) < c t) := by
  set M₁ := Miao.RecursiveContracts.lc_cumMult α₁
  set M₂ := Miao.RecursiveContracts.lc_cumMult α₂
  have hM₁ : ∀ s, 0 ≤ M₁ s := fun s => sum_nonneg fun i _ => h₁ i
  have hM₂ : ∀ s, 0 ≤ M₂ s := fun s => sum_nonneg fun i _ => h₂ i
  have hs₁ : M₁ (t + 1) = M₁ t + α₁ (t + 1) := (LS.IncentivesInsurance.eq_21_4_4 α₁).2 t
  have hs₂ : M₂ (t + 1) = M₂ t + α₂ (t + 1) := (LS.IncentivesInsurance.eq_21_4_4 α₂).2 t
  have hratio : ∀ s, du (c s) / du (1 - c s) = (φ₂ + M₂ s) / (φ₁ + M₁ s) := by
    intro s
    have m1 : 1 - c s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [(hc s).2], by linarith [(hc s).1]⟩
    rw [div_eq_div_iff (hpos _ m1).ne' (by linarith [hM₁ s])]
    linarith [hfoc s]
  have hρ := exercise_22_1_ratio_strictAnti hpos hanti
  have key : ∀ {a b : ℝ}, a ∈ Set.Ioo (0 : ℝ) 1 → b ∈ Set.Ioo (0 : ℝ) 1 →
      du a / du (1 - a) < du b / du (1 - b) → b < a := by
    intro a b ha hb h
    by_contra hcon
    rcases (not_lt.mp hcon).lt_or_eq with h' | h'
    · have := hρ ha hb h'
      simp only at this
      linarith
    · subst h'; linarith
  refine ⟨hratio t, fun ha hb => ?_, fun ha hb => ?_, fun ha hb => ?_⟩
  · have : du (c (t + 1)) / du (1 - c (t + 1)) = du (c t) / du (1 - c t) := by
      rw [hratio, hratio, hs₁, hs₂, ha, hb, add_zero, add_zero]
    exact (hρ.injOn (hc _) (hc _) this)
  · apply key (hc _) (hc _)
    rw [hratio, hratio, hs₁, hs₂, hb, add_zero]
    exact div_lt_div_of_pos_left (by linarith [hM₂ t]) (by linarith [hM₁ t]) (by linarith)
  · apply key (hc _) (hc _)
    rw [hratio, hratio, hs₁, hs₂, ha, add_zero]
    exact div_lt_div_of_pos_right (by linarith) (by linarith [hM₁ t])

/-! ### Exercise 22.2 -/

/-- LS, Exercise 22.2, p. 980: the autarky values of a party, `A(x) = U(share in x) +
β Σ_{x'} P(x, x') A(x')` on a finite Markov state space, are the unique solution of this
equation (the party in power takes the whole pie, the other gets nothing). -/
theorem exercise_22_2_autarky_unique {K : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {P : Fin K → Fin K → ℝ} (hP : ∀ x x', 0 ≤ P x x') (hP1 : ∀ x, ∑ x', P x x' = 1)
    (r : Fin K → ℝ) {A A' : Fin K → ℝ} (hA : ∀ x, A x = r x + β * ∑ x', P x x' * A x')
    (hA' : ∀ x, A' x = r x + β * ∑ x', P x x' * A' x') : A = A' := by
  funext x
  obtain ⟨x₀, -, hx₀⟩ := exists_max_image univ (fun x => |A x - A' x|) ⟨x, mem_univ x⟩
  have e : A x₀ - A' x₀ = β * ∑ x', P x₀ x' * (A x' - A' x') := by
    rw [hA x₀, hA' x₀]
    simp only [mul_sub, sum_sub_distrib]
    ring
  have hb : |A x₀ - A' x₀| ≤ β * |A x₀ - A' x₀| := by
    calc |A x₀ - A' x₀| = β * |∑ x', P x₀ x' * (A x' - A' x')| := by
          rw [e, abs_mul, abs_of_nonneg hβ0]
      _ ≤ β * ∑ x', |P x₀ x' * (A x' - A' x')| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hβ0
      _ ≤ β * ∑ x', P x₀ x' * |A x₀ - A' x₀| := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun x' _ => ?_) hβ0
          rw [abs_mul, abs_of_nonneg (hP x₀ x')]
          exact mul_le_mul_of_nonneg_left (hx₀ x' (mem_univ _)) (hP x₀ x')
      _ = β * |A x₀ - A' x₀| := by rw [← sum_mul, hP1, one_mul]
  have h0 : |A x₀ - A' x₀| = 0 := by
    have := abs_nonneg (A x₀ - A' x₀)
    nlinarith
  have := hx₀ x (mem_univ x)
  rw [h0] at this
  have := abs_nonpos_iff.mp this
  linarith

/-- The Dixit–Grossman–Gul recursive contract (Exercise 22.2): in state `x`, with party 2
promised `w₀`, choose party 1's share `y ∈ [0, 1]` and promises `w'` to party 2, subject to promise
keeping for party 2 and both parties' participation constraints (autarky values `A₁`, `A₂`). -/
def dggSet {K : ℕ} (U : ℝ → ℝ) (β : ℝ) (P : Fin K → Fin K → ℝ) (A₁ A₂ : Fin K → ℝ)
    (V : Fin K → ℝ → ℝ) (x : Fin K) (w₀ : ℝ) : Set ℝ :=
  {r | ∃ y : ℝ, ∃ w : Fin K → ℝ, y ∈ Set.Icc 0 1 ∧
    w₀ ≤ U (1 - y) + β * ∑ x', P x x' * w x' ∧
    A₁ x ≤ U y + β * ∑ x', P x x' * V x' (w x') ∧
    A₂ x ≤ U (1 - y) + β * ∑ x', P x x' * w x' ∧
    r = U y + β * ∑ x', P x x' * V x' (w x')}

/-- The Bellman operator of the Dixit–Grossman–Gul contract (Exercise 22.2): `V(w₀, x)` is the
best value for party 1 when party 2 is promised `w₀`. -/
noncomputable def dggT {K : ℕ} (U : ℝ → ℝ) (β : ℝ) (P : Fin K → Fin K → ℝ) (A₁ A₂ : Fin K → ℝ)
    (V : Fin K → ℝ → ℝ) (x : Fin K) (w₀ : ℝ) : ℝ :=
  sSup (dggSet U β P A₁ A₂ V x w₀)

/-- LS, Exercise 22.2, p. 980: the Bellman operator of the recursive contract is monotone in the
continuation value function (Blackwell's monotonicity condition). -/
theorem exercise_22_2_mono {K : ℕ} (U : ℝ → ℝ) {β : ℝ} (hβ : 0 ≤ β) {P : Fin K → Fin K → ℝ}
    (hP : ∀ x x', 0 ≤ P x x') (A₁ A₂ : Fin K → ℝ) {V V' : Fin K → ℝ → ℝ}
    (hVV : ∀ x w, V x w ≤ V' x w) (x : Fin K) (w₀ : ℝ)
    (hne : (dggSet U β P A₁ A₂ V x w₀).Nonempty) (hbdd : BddAbove (dggSet U β P A₁ A₂ V' x w₀)) :
    dggT U β P A₁ A₂ V x w₀ ≤ dggT U β P A₁ A₂ V' x w₀ := by
  refine csSup_le hne ?_
  rintro r ⟨y, w, hy, h1, h2, h3, rfl⟩
  have hle : ∑ x', P x x' * V x' (w x') ≤ ∑ x', P x x' * V' x' (w x') :=
    sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left (hVV x' _) (hP x x')
  have hle' := mul_le_mul_of_nonneg_left hle hβ
  exact le_trans (by linarith) (le_csSup hbdd ⟨y, w, hy, h1, by linarith, h3, rfl⟩)

/-! ### Exercise 22.3 -/

/-- The quadratic utility of Exercise 22.3, `u(c) = 4c − c²/2`. -/
noncomputable def u223 (c : ℝ) : ℝ := 4 * c - c ^ 2 / 2

/-- LS, Exercise 22.3(a), p. 981: in the memoryless contract the high-endowment household gives
`τ` to the other; with `v(τ) = ½[u(2 − τ) + u(τ)]/(1 − β)` and `v_aut = ½[u(2) + u(0)]/(1 − β)`
its participation constraint `u(2 − τ) + βv(τ) ≥ u(2) + βv_aut` is `τ(6β − 4 − τ) ≥ 0`:
`(1 − β)[lhs − rhs] = τ(6β − 4 − τ)/2`. -/
theorem exercise_22_3_pc {β : ℝ} (hβ1 : β < 1) (τ : ℝ) :
    (1 - β) * (u223 (2 - τ) + β * (1 / 2 * (u223 (2 - τ) + u223 τ) / (1 - β)) -
      (u223 2 + β * (1 / 2 * (u223 2 + u223 0) / (1 - β)))) = τ * (6 * β - 4 - τ) / 2 := by
  have h : (1 - β) ≠ 0 := by linarith
  unfold u223
  field_simp
  ring

/-- LS, Exercise 22.3(a), p. 981: at `β = .8` the sustainable memoryless transfers are
`τ ∈ [0, .8]`, and ex ante welfare `½[u(2 − τ) + u(τ)]` is maximised among them at `τ = .8`
(consumptions `1.2` and `.8`). -/
theorem exercise_22_3_a :
    (∀ τ ∈ Set.Icc (0 : ℝ) 2, (0 ≤ τ * (6 * (4 / 5) - 4 - τ) / 2 ↔ τ ≤ 4 / 5)) ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) (4 / 5), u223 (2 - τ) + u223 τ ≤ u223 (2 - 4 / 5) + u223 (4 / 5) := by
  refine ⟨fun τ hτ => ⟨fun h => ?_, fun h => ?_⟩, fun τ hτ => ?_⟩
  · by_contra hc
    have hc' := not_le.mp hc
    nlinarith [hτ.1]
  · exact div_nonneg (mul_nonneg hτ.1 (by linarith)) (by norm_num)
  · unfold u223
    nlinarith [hτ.1, hτ.2]

/-- LS, Exercise 22.3(b), p. 981: a history-dependent symmetric stationary contract that gives
`c` to the high-endowment household and `2 − c` to the other has a single continuation value
(promise keeping as in (22.10.1)), equal to the memoryless value; so history dependence does not
improve on part (a) for the equal-weight planner ("amnesia overwhelms memory", §22.10). -/
theorem exercise_22_3_b {β vp vm c : ℝ} (hβ1 : β < 1)
    (hp : vp = 1 / 2 * (u223 c + β * vp) + 1 / 2 * (u223 (2 - c) + β * vm))
    (hm : vm = 1 / 2 * (u223 c + β * vp) + 1 / 2 * (u223 (2 - c) + β * vm)) :
    vp = vm ∧ vp = 1 / 2 * (u223 c + u223 (2 - c)) / (1 - β) := by
  obtain ⟨h1, h2⟩ := eq_22_10_1 hβ1 hp hm
  refine ⟨h1, by rw [h2]; ring⟩

/-- LS, Exercise 22.3(c), p. 981: for `β ≥ 5/6` full insurance (`τ = 1`) is sustainable. -/
theorem exercise_22_3_c_full {β : ℝ} (hβ : 5 / 6 ≤ β) : 0 ≤ 1 * (6 * β - 4 - 1) / 2 := by
  linarith

/-- LS, Exercise 22.3(c), p. 981: for `β ≤ 2/3` only autarky (`τ = 0`) is sustainable; in
particular as `β → 0` the contract becomes autarky. -/
theorem exercise_22_3_c_autarky {β : ℝ} (hβ : β ≤ 2 / 3) {τ : ℝ} (hτ : 0 ≤ τ)
    (hpc : 0 ≤ τ * (6 * β - 4 - τ) / 2) : τ = 0 := by
  by_contra h
  have hτ' : 0 < τ := lt_of_le_of_ne hτ (Ne.symm h)
  have : τ * (6 * β - 4 - τ) < 0 := mul_neg_of_pos_of_neg hτ' (by linarith)
  linarith

/-! ### Exercise 22.4 -/

/-- The utility of Exercise 22.4 with `b = 5`, `γ = 2`: `u(c) = −1/(c + 5)`. -/
noncomputable def u224 (c : ℝ) : ℝ := -1 / (c + 5)

/-- LS, Exercise 22.4, p. 981: the discounted value of the 2-periodic stream `a, b, a, b, …` is
`(a + βb)/(1 − β²)`. -/
theorem exercise_22_4_periodic {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (a b : ℝ) :
    ∑' t : ℕ, β ^ t * (if Even t then a else b) = (a + β * b) / (1 - β ^ 2) := by
  have hβ2 : β ^ 2 < 1 := by nlinarith
  have hg := summable_geometric_of_lt_one (pow_nonneg hβ0 2) hβ2
  have he : ∀ k : ℕ, β ^ (2 * k) * (if Even (2 * k) then a else b) = (β ^ 2) ^ k * a := by
    intro k; simp [pow_mul]
  have ho : ∀ k : ℕ, β ^ (2 * k + 1) * (if Even (2 * k + 1) then a else b) =
      (β ^ 2) ^ k * (β * b) := by
    intro k
    have hk : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)
    simp only [hk, ite_false, pow_succ, pow_mul]
    ring
  rw [← tsum_even_add_odd (by simp only [he]; exact hg.mul_right a)
    (by simp only [ho]; exact hg.mul_right (β * b))]
  simp only [he, ho, tsum_mul_right, tsum_geometric_of_lt_one (pow_nonneg hβ0 2) hβ2]
  have : (1 - β ^ 2) ≠ 0 := by linarith
  field_simp

/-- LS, Exercise 22.4(a), p. 982: at `β = .8` the autarky values are
`v_aut,h = [u(1.5) + βu(.5)]/(1 − β²) = −1070/1287` and
`v_aut,ℓ = [u(.5) + βu(1.5)]/(1 − β²) = −1090/1287`. -/
theorem exercise_22_4_a :
    (u224 (3 / 2) + 4 / 5 * u224 (1 / 2)) / (1 - (4 / 5) ^ 2) = -1070 / 1287 ∧
      (u224 (1 / 2) + 4 / 5 * u224 (3 / 2)) / (1 - (4 / 5) ^ 2) = -1090 / 1287 := by
  unfold u224; norm_num

/-- LS, Exercise 22.4(b), p. 982: with prices `q_t = βᵗ` (constant consumption makes every
marginal rate of substitution `βᵗ`), a constant consumption `c` meets type 1's budget,
`c/(1 − β) = (1.5 + .5β)/(1 − β²)`, if and only if `c = 1 + .5(1 − β)/(1 + β) = 19/18`; type 2
then consumes `17/18`, and the allocation clears the market. -/
theorem exercise_22_4_b (c : ℝ) :
    (c / (1 - 4 / 5) = (3 / 2 + 4 / 5 * (1 / 2)) / (1 - (4 / 5) ^ 2) ↔ c = 19 / 18) ∧
      (17 / 18 : ℝ) / (1 - 4 / 5) = (1 / 2 + 4 / 5 * (3 / 2)) / (1 - (4 / 5) ^ 2) ∧
      (19 / 18 : ℝ) + 17 / 18 = 1 / 2 + 3 / 2 := by
  refine ⟨⟨fun h => ?_, fun h => by rw [h]; norm_num⟩, by norm_num, by norm_num⟩
  norm_num at h
  linarith

/-- LS, Exercise 22.4(c), p. 982: the competitive-equilibrium values are
`v₁^CE = u(19/18)/(1 − β) = −90/109` and `v₂^CE = u(17/18)/(1 − β) = −90/107`. -/
theorem exercise_22_4_c :
    u224 (19 / 18) / (1 - 4 / 5) = -90 / 109 ∧ u224 (17 / 18) / (1 - 4 / 5) = -90 / 107 := by
  unfold u224; norm_num

/-- LS, Exercise 22.4(d), p. 982: at every odd date type 2 has the high endowment and strictly
prefers autarky, `v₂^CE = −90/107 < v_aut,h = −1070/1287`: the competitive allocation is not
self-enforcing. -/
theorem exercise_22_4_d : (-90 / 107 : ℝ) < -1070 / 1287 := by norm_num

/-- LS, Exercise 22.4(d), p. 982, correction: the claim holds at odd dates only. At every even
date (including `t > 0`) neither household prefers autarky: type 1 (high endowment) has
`−90/109 > −1070/1287` and type 2 (low endowment) has `−90/107 > −1090/1287`. -/
theorem exercise_22_4_d_even_false :
    ¬ ((-90 / 109 : ℝ) < -1070 / 1287 ∨ (-90 / 107 : ℝ) < -1090 / 1287) := by norm_num

/-- LS, Exercise 22.4(f), p. 982: the periodic allocation `č, 2 − č, č, …` with `č = 125/107`
makes the participation constraint of the high-endowment household bind,
`u(č) + βu(2 − č) = u(1.5) + βu(.5)`, leaves that of the low-endowment household slack, and gives
`v_h = v_aut,h = −1070/1287` and `v_ℓ = −17227/20592`. -/
theorem exercise_22_4_f :
    u224 (125 / 107) + 4 / 5 * u224 (2 - 125 / 107) = u224 (3 / 2) + 4 / 5 * u224 (1 / 2) ∧
      u224 (1 / 2) + 4 / 5 * u224 (3 / 2) < u224 (2 - 125 / 107) + 4 / 5 * u224 (125 / 107) ∧
      (u224 (125 / 107) + 4 / 5 * u224 (2 - 125 / 107)) / (1 - (4 / 5) ^ 2) = -1070 / 1287 ∧
      (u224 (2 - 125 / 107) + 4 / 5 * u224 (125 / 107)) / (1 - (4 / 5) ^ 2) =
        -17227 / 20592 := by
  unfold u224; norm_num

/-- LS, Exercise 22.4(f), p. 982: among periodic allocations with `č ∈ [1, 2)`, the high
household's participation constraint holds exactly for `č ∈ [125/107, 3/2]`; the efficient
self-enforcing one (the most consumption smoothing) is `č = 125/107`. -/
theorem exercise_22_4_f_iff {c : ℝ} (hc : c ∈ Set.Ico (1 : ℝ) 2) :
    u224 (3 / 2) + 4 / 5 * u224 (1 / 2) ≤ u224 c + 4 / 5 * u224 (2 - c) ↔
      c ∈ Set.Icc (125 / 107 : ℝ) (3 / 2) := by
  have h1 : 0 < c + 5 := by linarith [hc.1]
  have h2 : 0 < 2 - c + 5 := by linarith [hc.2]
  have key : u224 c + 4 / 5 * u224 (2 - c) - (u224 (3 / 2) + 4 / 5 * u224 (1 / 2)) =
      -(214 * c ^ 2 - 571 * c + 375) / (715 * ((c + 5) * (2 - c + 5))) := by
    unfold u224
    field_simp
    ring
  have hden : 0 < 715 * ((c + 5) * (2 - c + 5)) := by positivity
  constructor
  · intro h
    have : 0 ≤ -(214 * c ^ 2 - 571 * c + 375) / (715 * ((c + 5) * (2 - c + 5))) := by
      rw [← key]; linarith
    have hq : 214 * c ^ 2 - 571 * c + 375 ≤ 0 := by
      have := (div_nonneg_iff.mp this)
      rcases this with ⟨h3, _⟩ | ⟨_, h4⟩
      · linarith
      · linarith
    constructor <;> nlinarith
  · rintro ⟨h3, h4⟩
    have hq : 214 * c ^ 2 - 571 * c + 375 ≤ 0 := by nlinarith
    have : 0 ≤ -(214 * c ^ 2 - 571 * c + 375) / (715 * ((c + 5) * (2 - c + 5))) :=
      div_nonneg (by linarith) hden.le
    linarith [key]

/-- LS, Exercise 22.4(g), p. 982: with `u'(c) = (c + 5)⁻²`, the complete-markets rate is
`β⁻¹ = 5/4`; with the enforcement constraints the rate from a date to the next is
`u'(č)/(βu'(2 − č)) = 676/605`, constant over time and lower. -/
theorem exercise_22_4_g :
    (1 / (125 / 107 + 5) ^ 2) / (4 / 5 * (1 / (2 - 125 / 107 + 5) ^ 2)) = (676 / 605 : ℝ) ∧
      (676 / 605 : ℝ) < 1 / (4 / 5) := by
  norm_num

/-- LS, Exercise 22.4(h), p. 982: full smoothing `č = 1` satisfies the high household's
participation constraint, `(1 + β)u(1) ≥ u(1.5) + βu(.5)`, exactly when `β ≥ 11/13`; at
`β = 11/13` it binds with equality, and from there on the two interest rates coincide at `β⁻¹`. -/
theorem exercise_22_4_h {β : ℝ} :
    (u224 (3 / 2) + β * u224 (1 / 2) ≤ u224 1 + β * u224 (2 - 1) ↔ 11 / 13 ≤ β) ∧
      u224 1 + 11 / 13 * u224 (2 - 1) = u224 (3 / 2) + 11 / 13 * u224 (1 / 2) := by
  unfold u224
  constructor
  · constructor <;> intro h <;> norm_num at h ⊢ <;> linarith
  · norm_num

/-! ### Exercise 22.5 -/

/-- LS, Exercise 22.5(a), p. 983: with equal weights and strictly concave `u`, the Pareto problem
`max u(c) + u(1 − c)` is solved uniquely by `c = ½`. -/
theorem exercise_22_5_a {u : ℝ → ℝ} (hu : StrictConcaveOn ℝ (Set.Icc 0 1) u) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hne : c ≠ 1 / 2) : u c + u (1 - c) < 2 * u (1 / 2) := by
  have hc' : 1 - c ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have hne' : c ≠ 1 - c := fun h => hne (by linarith)
  have := hu.2 hc hc' hne' (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at this
  rw [show 1 / 2 * c + 1 / 2 * (1 - c) = (1 / 2 : ℝ) by ring] at this
  linarith

/-- LS, Exercise 22.5(b), p. 983: with constant consumption `½` the price of a one-period
risk-free bond is `Σ_{y'} β · ½ · u'(½)/u'(½) = β`, so the gross rate is `β⁻¹`. -/
theorem exercise_22_5_b {β d : ℝ} (hd : d ≠ 0) :
    β * (1 / 2) * (d / d) + β * (1 / 2) * (d / d) = β := by
  rw [div_self hd]; ring

/-- LS, Exercise 22.5(c), p. 983: the ex ante autarky value is `½[u(y) + u(1 − y)]/(1 − β)`, and
after the endowment is observed it is `u(y_s) + βv_aut`. -/
theorem exercise_22_5_c {β : ℝ} (hβ1 : β < 1) (u : ℝ → ℝ) (y : ℝ) :
    vaut β (fun _ : Fin 2 => 1 / 2) ![1 - y, y] u = 1 / 2 / (1 - β) * (u y + u (1 - y)) ∧
      vaut β (fun _ : Fin 2 => 1 / 2) ![1 - y, y] u = ∑ s : Fin 2, 1 / 2 *
        (u (![1 - y, y] s) + β * vaut β (fun _ : Fin 2 => 1 / 2) ![1 - y, y] u) := by
  refine ⟨?_, env_vaut_recursion hβ1 (by norm_num) _ u⟩
  unfold vaut
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- LS, Exercise 22.5(e), p. 984: the complete-markets allocation `c = ½` forever is sustainable
iff `u(½)/(1 − β) ≥ u(y) + βv_aut`; the low-endowment household's constraint then holds
automatically for concave increasing `u` and `y ≥ ½`. -/
theorem exercise_22_5_e {u : ℝ → ℝ} {β y : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hy : y ∈ Set.Icc (1 / 2 : ℝ) 1) (hmono : MonotoneOn u (Set.Icc 0 1))
    (hconc : ConcaveOn ℝ (Set.Icc 0 1) u) :
    (u y + β * (1 / 2 / (1 - β) * (u y + u (1 - y))) ≤ u (1 / 2) + β * (u (1 / 2) / (1 - β)) ↔
      u y + β * (1 / 2 / (1 - β) * (u y + u (1 - y))) ≤ u (1 / 2) / (1 - β)) ∧
      u (1 - y) + β * (1 / 2 / (1 - β) * (u y + u (1 - y))) ≤ u (1 / 2) / (1 - β) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have hsplit : u (1 / 2) + β * (u (1 / 2) / (1 - β)) = u (1 / 2) / (1 - β) := by
    field_simp; ring
  refine ⟨by rw [hsplit], ?_⟩
  have hm1 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], hy.2⟩
  have hm2 : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hJ := hconc.2 hm1 hm2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at hJ
  rw [show 1 / 2 * y + 1 / 2 * (1 - y) = (1 / 2 : ℝ) by ring] at hJ
  have hlow : u (1 - y) ≤ u (1 / 2) :=
    hmono hm2 ⟨by norm_num, by norm_num⟩ (by linarith [hy.1])
  rw [← hsplit]
  have hk : 0 ≤ β / (1 - β) := div_nonneg hβ0 (by linarith)
  have e : β * (1 / 2 / (1 - β) * (u y + u (1 - y))) =
      β / (1 - β) * (1 / 2 * (u y + u (1 - y))) := by
    field_simp
  have e2 : β * (u (1 / 2) / (1 - β)) = β / (1 - β) * u (1 / 2) := by field_simp
  rw [e, e2]
  have := mul_le_mul_of_nonneg_left (show 1 / 2 * (u y + u (1 - y)) ≤ u (1 / 2) by linarith) hk
  linarith

/-- LS, Exercise 22.5(i), pp. 984–985: when the constraints bind (`c > ½`), the Alvarez–Jermann
risk-free rate `R = 1/(β · ½[1 + u'(1 − c)/u'(c)])` is strictly below the complete-markets rate
`β⁻¹`. -/
theorem exercise_22_5_i {du : ℝ → ℝ} (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < du x)
    (hanti : StrictAntiOn du (Set.Ioo 0 1)) {β c : ℝ} (hβ : 0 < β) (hc : 1 / 2 < c)
    (hc1 : c < 1) : 1 / (β * (1 / 2) * (1 + du (1 - c) / du c)) < 1 / β := by
  have m1 : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hc1⟩
  have m2 : 1 - c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hr : 1 < du (1 - c) / du c := (one_lt_div (hpos c m1)).mpr (hanti m2 m1 (by linarith))
  exact one_div_lt_one_div_of_lt hβ (by nlinarith)

end LS.NoCommitment
