/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.Exercises1
import LSCompleteMarkets.Exercises2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exercises 8.5, 8.9 and 8.10: deterministic cyclical endowments and corners

Ljungqvist and Sargent (LS), Chapter 8, Exercises 8.5, 8.9, 8.10, pp. 307, 312–314.

Consumer optimality against a price system, over an arbitrary set `H` of dates (or date–history
nodes) with discount-probability weights `w` and prices `q`:

* logarithmic utility: if `w = μ q c*` (the first-order condition) then `c*` maximises
  `Σ w log c` subject to `Σ q c ≤ Σ q c*` (`ls_log_optimal`); zero weights are allowed (nodes a
  consumer believes impossible);
* linear utility: if `w ≤ μ q` with equality where `c* > 0`, then `c* ≥ 0` maximises `Σ w c`
  (`ls_linear_optimal`), the Kuhn–Tucker conditions with the corner `c ≥ 0`;
* concave utility with constant consumption and `q_t = βᵗ` (`ls_concave_const_optimal`).

Exercise 8.5 (endowments `1, 0, 0, 1, …` and `0, 1, 1, 0, …`): `q_t = βᵗ`, consumer 1 consumes
`1/(1 + β + β²)` and consumer 2 `(β + β²)/(1 + β + β²)` (`exercise_8_5_b`); a claim to `.05`
each period costs `.05/(1 − β)` (`exercise_8_5_c`).

Exercise 8.9 = 8.10(a)–(c) (linear type 1 with `y¹ = μ`, log type 2 with `y² = 0, α, 0, α, …`,
`α = μ(1 + β⁻¹)`): `q_t = βᵗ`, `c² = μ`, `c¹ = y²` (`exercise_8_9_b`); both time-0 wealths are
`μ/(1 − β)` (`exercise_8_9_c`); with sequential trading of one-period claims (price `β`) the
holdings are `a² = 0` in even and `−μ/β` in odd periods (`exercise_8_9_e`); the gross interest
rate is `1/β` in every period (`exercise_8_10_b`).

Exercise 8.10(d)–(e) (`α > μ(1 + β⁻¹)`): with `k = αβ/(1 + β) > μ`, consumer 1 consumes `0` in
even periods (a corner) and `μ + α − k` in odd periods, consumer 2 consumes `μ` and `k`, and the
prices are `q_t = βᵗ k/μ` (even `t`) and `βᵗ` (odd `t`) (`exercise_8_10_d`). The gross interest
rate is `k/(μβ) > 1/β` from even to odd periods and `μ/(kβ) < 1/β` from odd to even periods
(`exercise_8_10_e`): it is higher than in part (b) in one half of the periods and lower in the
other, with the same two-period rate `1/β²`.

Correction. Exercise 8.10(d) says "The endowment of consumer 1 continues to be 1 each period";
it is `μ`.
-/

namespace LS.CompleteMarkets

open Real Filter

/-- Consumer optimality with logarithmic utility. If `w = μ q c*` with `μ > 0`, `q ≥ 0`, and
`c* > 0` wherever `w > 0`, then for every plan `c ≥ 0` (positive where `w > 0`) that costs no more
than `c*`, `Σ w log c ≤ Σ w log c*` (sums over any index set, with the stated summability). -/
theorem ls_log_optimal {H : Type*} {w q cs c : H → ℝ} {mu : ℝ} (hmu : 0 < mu)
    (hq : ∀ x, 0 ≤ q x) (hfoc : ∀ x, w x = mu * q x * cs x) (hcs : ∀ x, 0 < w x → 0 < cs x)
    (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, 0 ≤ c x) (hcpos : ∀ x, 0 < w x → 0 < c x)
    (s1 : Summable fun x ↦ w x * log (c x)) (s2 : Summable fun x ↦ w x * log (cs x))
    (s3 : Summable fun x ↦ q x * c x) (s4 : Summable fun x ↦ q x * cs x)
    (hbud : ∑' x, q x * c x ≤ ∑' x, q x * cs x) :
    ∑' x, w x * log (c x) ≤ ∑' x, w x * log (cs x) := by
  have hpt : ∀ x, w x * log (c x) ≤
      w x * log (cs x) + (mu * (q x * c x) - mu * (q x * cs x)) := by
    intro x
    rcases (hw x).eq_or_lt with h0 | hpos
    · rw [← h0]
      have : mu * q x * cs x = 0 := by rw [← hfoc]; exact h0.symm
      have : 0 ≤ mu * (q x * c x) := mul_nonneg hmu.le (mul_nonneg (hq x) (hc x))
      nlinarith
    · have hcs' := hcs x hpos
      have e := mul_le_mul_of_nonneg_left (ls_ex1_log_le (hcpos x hpos) hcs') (hw x)
      have : w x * (c x / cs x) = mu * (q x * c x) := by
        rw [hfoc x]; field_simp
      nlinarith [hfoc x]
  have hsum : Summable fun x ↦ w x * log (cs x) + (mu * (q x * c x) - mu * (q x * cs x)) :=
    s2.add ((s3.mul_left mu).sub (s4.mul_left mu))
  have h := s1.tsum_le_tsum hpt hsum
  rw [s2.tsum_add ((s3.mul_left mu).sub (s4.mul_left mu)),
    (s3.mul_left mu).tsum_sub (s4.mul_left mu), s3.tsum_mul_left, s4.tsum_mul_left] at h
  nlinarith

/-- Consumer optimality with linear utility (Kuhn–Tucker). If `w ≤ μ q` everywhere with equality
where `c* > 0`, then for every plan `c ≥ 0` costing no more than `c* ≥ 0`, `Σ w c ≤ Σ w c*`. -/
theorem ls_linear_optimal {H : Type*} {w q cs c : H → ℝ} {mu : ℝ} (hmu : 0 ≤ mu)
    (hle : ∀ x, w x ≤ mu * q x) (hslack : ∀ x, (mu * q x - w x) * cs x = 0)
    (hc : ∀ x, 0 ≤ c x) (s1 : Summable fun x ↦ w x * c x)
    (s3 : Summable fun x ↦ q x * c x) (s4 : Summable fun x ↦ q x * cs x)
    (hbud : ∑' x, q x * c x ≤ ∑' x, q x * cs x) :
    ∑' x, w x * c x ≤ ∑' x, w x * cs x := by
  have h1 : ∑' x, w x * c x ≤ ∑' x, mu * (q x * c x) :=
    s1.tsum_le_tsum (fun x ↦ by nlinarith [hle x, hc x]) (s3.mul_left mu)
  have h2 : ∑' x, w x * cs x = ∑' x, mu * (q x * cs x) :=
    tsum_congr fun x ↦ by linarith [hslack x]
  rw [s3.tsum_mul_left] at h1
  rw [h2, s4.tsum_mul_left]
  nlinarith

/-- Consumer optimality with a concave utility, prices `q_t = βᵗ` and constant consumption
`c* > 0`: every positive plan with `Σ βᵗ c_t ≤ Σ βᵗ c*` gives `Σ βᵗ u(c_t) ≤ Σ βᵗ u(c*)`
(nonnegative marginal utility `u'(c*)`, the multiplier). -/
theorem ls_concave_const_optimal {u : ℝ → ℝ} (hu : ConcaveOn ℝ (Set.Ioi 0) u) {cs du β : ℝ}
    (hcs : 0 < cs) (hd : HasDerivAt u du cs) (hdu : 0 ≤ du) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {c : ℕ → ℝ} (hc : ∀ t, 0 < c t) (s1 : Summable fun t ↦ β ^ t * u (c t))
    (s3 : Summable fun t ↦ β ^ t * c t) (hbud : ∑' t, β ^ t * c t ≤ ∑' t, β ^ t * cs) :
    ∑' t, β ^ t * u (c t) ≤ ∑' t, β ^ t * u cs := by
  have hg := summable_geometric_of_lt_one hβ0 hβ1
  have hpt : ∀ t, β ^ t * u (c t) ≤ β ^ t * u cs + du * (β ^ t * c t - β ^ t * cs) := by
    intro t
    have e := mul_le_mul_of_nonneg_left (ls_concave_tangent hu hcs (hc t) hd)
      (pow_nonneg hβ0 t)
    nlinarith
  have hs : Summable fun t ↦ β ^ t * u cs + du * (β ^ t * c t - β ^ t * cs) :=
    (hg.mul_right _).add ((s3.sub (hg.mul_right cs)).mul_left du)
  have h := s1.tsum_le_tsum hpt hs
  rw [(hg.mul_right _).tsum_add ((s3.sub (hg.mul_right cs)).mul_left du),
    (s3.sub (hg.mul_right cs)).tsum_mul_left, s3.tsum_sub (hg.mul_right cs)] at h
  nlinarith [mul_nonneg hdu (sub_nonneg.mpr hbud)]

/-- Sums over a residue class: `Σ_{t ≡ r (mod n)} βᵗ = βʳ/(1 − βⁿ)`. -/
theorem ls_hasSum_mod {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {n r : ℕ} (hn : 0 < n) (hr : r < n) :
    HasSum (fun t : ℕ ↦ if t % n = r then β ^ t else 0) (β ^ r * (1 - β ^ n)⁻¹) := by
  have hβn : β ^ n < 1 := pow_lt_one₀ hβ0 hβ1 hn.ne'
  have hg : Function.Injective fun k : ℕ ↦ n * k + r := fun a b h ↦ by
    simp only at h; exact Nat.eq_of_mul_eq_mul_left hn (by omega)
  rw [← hg.hasSum_iff]
  · have : (fun k : ℕ ↦ β ^ r * (β ^ n) ^ k) =
        (fun t : ℕ ↦ if t % n = r then β ^ t else 0) ∘ fun k ↦ n * k + r := by
      funext k
      simp only [Function.comp_apply, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, ↓reduceIte]
      rw [pow_add, ← pow_mul, mul_comm]
    rw [← this]
    exact (hasSum_geometric_of_lt_one (pow_nonneg hβ0 n) hβn).mul_left _
  · intro t ht
    split_ifs with h
    · exact absurd ⟨t / n, by rw [← h]; exact Nat.div_add_mod t n⟩ ht
    · rfl

/-- The endowment of consumer 1 in Exercise 8.5: `1, 0, 0, 1, 0, 0, …`. -/
def ls_ex85y1 (t : ℕ) : ℝ := if t % 3 = 0 then 1 else 0

theorem ls_ex85_value1 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    HasSum (fun t ↦ β ^ t * ls_ex85y1 t) ((1 - β ^ 3)⁻¹) := by
  have h := ls_hasSum_mod hβ0 hβ1 (n := 3) (r := 0) (by norm_num) (by norm_num)
  simp only [pow_zero, one_mul] at h
  convert h using 2 with t
  simp only [ls_ex85y1]; split_ifs <;> simp

/-- LS, Exercise 8.5(b), p. 307: with `q_t = βᵗ` (the marginal utility of the constant
consumption absorbed into the multiplier), consumer 1's budget `Σ βᵗ c¹ = Σ βᵗ y¹_t` gives
`c¹ = 1/(1 + β + β²)`, consumer 2's budget gives `c² = (β + β²)/(1 + β + β²)`, and
`c¹ + c² = 1 = y¹_t + y²_t`. Each consumer's plan is optimal (`ls_concave_const_optimal`). -/
theorem exercise_8_5_b {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    HasSum (fun t ↦ β ^ t * (1 / (1 + β + β ^ 2))) ((1 - β ^ 3)⁻¹) ∧
      HasSum (fun t ↦ β ^ t * ((β + β ^ 2) / (1 + β + β ^ 2)))
        ((1 - β)⁻¹ - (1 - β ^ 3)⁻¹) ∧
      HasSum (fun t ↦ β ^ t * (1 - ls_ex85y1 t)) ((1 - β)⁻¹ - (1 - β ^ 3)⁻¹) ∧
      1 / (1 + β + β ^ 2) + (β + β ^ 2) / (1 + β + β ^ 2) = 1 := by
  have hg := hasSum_geometric_of_lt_one hβ0 hβ1
  have hd : 0 < 1 + β + β ^ 2 := by positivity
  have h1β : 0 < 1 - β := by linarith
  have e3 : 1 - β ^ 3 = (1 - β) * (1 + β + β ^ 2) := by ring
  refine ⟨?_, ?_, ?_, by field_simp; ring⟩
  · convert hg.mul_right (1 / (1 + β + β ^ 2)) using 1
    rw [e3]; field_simp
  · convert hg.mul_right ((β + β ^ 2) / (1 + β + β ^ 2)) using 1
    rw [e3]; field_simp; ring
  · have := hg.sub (ls_ex85_value1 hβ0 hβ1)
    convert this using 1
    funext t; ring

/-- LS, Exercise 8.5(c), p. 307: a claim to `.05` units of consumption every period costs
`Σ βᵗ · .05 = .05/(1 − β)`. -/
theorem exercise_8_5_c {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    HasSum (fun t ↦ β ^ t * (5 / 100)) ((5 / 100) / (1 - β)) := by
  convert (hasSum_geometric_of_lt_one hβ0 hβ1).mul_right (5 / 100) using 1
  rw [div_eq_mul_inv, mul_comm]

/-- The endowment of type 2 in Exercises 8.9–8.10: `0` in even and `α` in odd periods. -/
def ls_ex89y2 (α : ℝ) (t : ℕ) : ℝ := if t % 2 = 1 then α else 0

theorem ls_hasSum_odd {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x : ℝ) :
    HasSum (fun t ↦ β ^ t * ls_ex89y2 x t) (x * (β * (1 - β ^ 2)⁻¹)) := by
  have h := (ls_hasSum_mod hβ0 hβ1 (n := 2) (r := 1) (by norm_num) (by norm_num)).mul_left x
  simp only [pow_one] at h
  convert h using 2 with t
  simp only [ls_ex89y2]; split_ifs <;> ring

theorem ls_hasSum_even {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x : ℝ) :
    HasSum (fun t ↦ β ^ t * (if t % 2 = 1 then 0 else x)) (x * (1 - β ^ 2)⁻¹) := by
  have h := (ls_hasSum_mod hβ0 hβ1 (n := 2) (r := 0) (by norm_num) (by norm_num)).mul_left x
  simp only [pow_zero, one_mul] at h
  convert h using 2 with t
  have := Nat.mod_two_eq_zero_or_one t
  split_ifs <;> first | (exfalso; omega) | ring

/-- LS, Exercise 8.9(b), p. 313 (= Exercise 8.10(b)): with `q_t = βᵗ`, `α = μ(1 + β⁻¹)`, the
allocation `c²_t = μ`, `c¹_t = y²_t` clears the market (`c¹ + c² = μ + y²`) and both budgets
hold: `Σ βᵗ c¹_t = Σ βᵗ μ` and `Σ βᵗ c²_t = Σ βᵗ y²_t`, both equal to `μ/(1 − β)`. The
consumers' optimality: type 2 by `ls_log_optimal` (`w = βᵗ = μ⁻¹ q c²`), type 1 by
`ls_linear_optimal` (`w = q`). -/
theorem exercise_8_9_b {β μ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ t, ls_ex89y2 (μ * (1 + β⁻¹)) t + μ = μ + ls_ex89y2 (μ * (1 + β⁻¹)) t) ∧
      HasSum (fun t ↦ β ^ t * ls_ex89y2 (μ * (1 + β⁻¹)) t) (μ * (1 - β)⁻¹) ∧
      HasSum (fun t ↦ β ^ t * μ) (μ * (1 - β)⁻¹) ∧
      (∀ t, β ^ t = μ⁻¹ * β ^ t * μ ∨ μ = 0) := by
  refine ⟨fun t ↦ by ring, ?_, ?_, fun t ↦ ?_⟩
  · convert ls_hasSum_odd hβ0.le hβ1 (μ * (1 + β⁻¹)) using 1
    have : (1 - β ^ 2) = (1 - β) * (1 + β) := by ring
    rw [this]; field_simp; ring
  · rw [mul_comm]; simp_rw [mul_comm _ μ]
    exact (hasSum_geometric_of_lt_one hβ0.le hβ1).mul_left μ
  · rcases eq_or_ne μ 0 with h | h
    · exact Or.inr h
    · left; field_simp

/-- LS, Exercise 8.9(b), the consumers' optimality: type 2 (logarithmic, `c² = μ > 0`) and
type 1 (linear, `c¹ = y² ≥ 0`) maximise against `q_t = βᵗ` (for any competing plans with the
stated summability and budgets). -/
theorem exercise_8_9_optimal {β μ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hμ : 0 < μ)
    {c : ℕ → ℝ} (hc : ∀ t, 0 < c t) (s1 : Summable fun t ↦ β ^ t * log (c t))
    (s3 : Summable fun t ↦ β ^ t * c t) (hbud : ∑' t, β ^ t * c t ≤ ∑' t, β ^ t * μ)
    {d : ℕ → ℝ} (hd : ∀ t, 0 ≤ d t) (s5 : Summable fun t ↦ β ^ t * d t)
    (hbud1 : ∑' t, β ^ t * d t ≤ ∑' t, β ^ t * ls_ex89y2 (μ * (1 + β⁻¹)) t) :
    ∑' t, β ^ t * log (c t) ≤ ∑' t, β ^ t * log μ ∧
      ∑' t, β ^ t * d t ≤ ∑' t, β ^ t * ls_ex89y2 (μ * (1 + β⁻¹)) t := by
  have hg := summable_geometric_of_lt_one hβ0.le hβ1
  refine ⟨ls_log_optimal (w := fun t ↦ β ^ t) (q := fun t ↦ β ^ t) (mu := μ⁻¹)
    (inv_pos.mpr hμ) (fun t ↦ by positivity) (fun t ↦ by field_simp) (fun _ _ ↦ hμ)
    (fun t ↦ by positivity) (fun t ↦ (hc t).le) (fun t _ ↦ hc t) s1 (hg.mul_right _) s3
    (hg.mul_right _) hbud, ?_⟩
  exact ls_linear_optimal (w := fun t ↦ β ^ t) (q := fun t ↦ β ^ t) (mu := 1) zero_le_one
    (fun t ↦ by simp) (fun t ↦ by simp) hd s5 s5 (ls_hasSum_odd hβ0.le hβ1 _).summable hbud1

/-- LS, Exercise 8.9(c), p. 313: the time-0 wealths `Σ βᵗ y¹_t = μ/(1 − β)` and
`Σ βᵗ y²_t = αβ/(1 − β²) = μ/(1 − β)` are equal. -/
theorem exercise_8_9_c {β μ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    HasSum (fun t ↦ β ^ t * μ) (μ * (1 - β)⁻¹) ∧
      HasSum (fun t ↦ β ^ t * ls_ex89y2 (μ * (1 + β⁻¹)) t) (μ * (1 - β)⁻¹) :=
  ⟨(exercise_8_9_b (μ := μ) hβ0 hβ1).2.2.1, (exercise_8_9_b hβ0 hβ1).2.1⟩

/-- LS, Exercise 8.9(d)–(e), p. 313: sequential trading. A one-period claim costs
`q_{t+1}/q_t = β`; type 2 holds `a²_t = 0` in even and `a²_t = −μ/β` in odd periods, type 1 holds
`a¹_t = −a²_t`, and both period budgets `c_t + β a_{t+1} = y_t + a_t` hold. -/
theorem exercise_8_9_e {β μ : ℝ} (hβ0 : 0 < β) (t : ℕ) :
    let a2 : ℕ → ℝ := fun t ↦ if t % 2 = 1 then -(μ / β) else 0
    let y2 := ls_ex89y2 (μ * (1 + β⁻¹))
    μ + β * a2 (t + 1) = y2 t + a2 t ∧
      y2 t + β * (-a2 (t + 1)) = μ + -a2 t := by
  intro a2 y2
  have hβ : β ≠ 0 := hβ0.ne'
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · have h' : (t + 1) % 2 = 1 := by omega
    simp only [a2, y2, ls_ex89y2, h, h', zero_ne_one, ↓reduceIte]
    constructor <;> field_simp <;> ring
  · have h' : (t + 1) % 2 = 0 := by omega
    simp only [a2, y2, ls_ex89y2, h, h', zero_ne_one, ↓reduceIte]
    constructor <;> field_simp <;> ring

/-- LS, Exercise 8.10(b), p. 314: with `q_t = βᵗ` the one-period gross interest rate
`q_t/q_{t+1} = 1/β` is the same in odd and even periods. -/
theorem exercise_8_10_b {β : ℝ} (hβ0 : 0 < β) (t : ℕ) : β ^ t / β ^ (t + 1) = 1 / β := by
  rw [pow_succ]; field_simp

/-- The price system of Exercise 8.10(d): `q_t = βᵗ k/μ` (even `t`), `βᵗ` (odd `t`). -/
noncomputable def ls_ex810q (β μ k : ℝ) (t : ℕ) : ℝ := if t % 2 = 1 then β ^ t else β ^ t * k / μ

/-- LS, Exercise 8.10(d), p. 314: if `α > μ(1 + β⁻¹)`, put `k = αβ/(1 + β)`, so `k > μ`. Against
the prices `ls_ex810q`: type 2's first-order condition `βᵗ = k⁻¹ q_t c²_t` holds with `c² = μ`
(even) and `k` (odd); type 1's Kuhn–Tucker conditions `βᵗ ≤ q_t`, with equality at odd dates
where `c¹ = μ + α − k > 0`, and `c¹ = 0` at even dates; the market clears; and type 2's budget
holds: `Σ q c² = Σ q y² = k/(1 − β)`. -/
theorem exercise_8_10_d {β μ α : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hμ : 0 < μ)
    (hα : μ * (1 + β⁻¹) < α) :
    let k := α * β / (1 + β)
    let c2 : ℕ → ℝ := fun t ↦ if t % 2 = 1 then k else μ
    let c1 : ℕ → ℝ := fun t ↦ if t % 2 = 1 then μ + α - k else 0
    μ < k ∧ 0 < μ + α - k ∧
      (∀ t, β ^ t = k⁻¹ * ls_ex810q β μ k t * c2 t) ∧
      (∀ t, β ^ t ≤ 1 * ls_ex810q β μ k t) ∧
      (∀ t, (1 * ls_ex810q β μ k t - β ^ t) * c1 t = 0) ∧
      (∀ t, c1 t + c2 t = μ + ls_ex89y2 α t) ∧
      HasSum (fun t ↦ ls_ex810q β μ k t * c2 t) (k * (1 - β)⁻¹) ∧
      HasSum (fun t ↦ ls_ex810q β μ k t * ls_ex89y2 α t) (k * (1 - β)⁻¹) := by
  intro k c2 c1
  have h1β : 0 < 1 + β := by linarith
  have hk : μ < k := by
    simp only [k]
    rw [lt_div_iff₀ h1β]
    have : μ * (1 + β⁻¹) * β = μ * (1 + β) := by field_simp; ring
    nlinarith
  have hk0 : 0 < k := hμ.trans hk
  have hc1 : 0 < μ + α - k := by
    simp only [k]
    have : α - α * β / (1 + β) = α / (1 + β) := by field_simp; ring
    have hα0 : 0 < α := by
      have : 0 < μ * (1 + β⁻¹) := by positivity
      linarith
    rw [add_sub_assoc, this]; positivity
  have e2 : (1 - β ^ 2) = (1 - β) * (1 + β) := by ring
  refine ⟨hk, hc1, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
  · simp only [c2, ls_ex810q]; split_ifs <;> field_simp
  · simp only [ls_ex810q, one_mul]; split_ifs
    · exact le_rfl
    · rw [mul_div_assoc]
      exact le_mul_of_one_le_right (by positivity) ((one_le_div hμ).mpr hk.le)
  · simp only [c1, ls_ex810q, one_mul]; split_ifs <;> ring
  · simp only [c1, c2, ls_ex89y2]; split_ifs <;> ring
  · have hodd := ls_hasSum_odd hβ0.le hβ1 k
    have hev := ls_hasSum_even hβ0.le hβ1 k
    convert hodd.add hev using 1
    · funext t; simp only [c2, ls_ex810q, ls_ex89y2]; split_ifs <;> field_simp <;> ring
    · rw [e2]; field_simp; ring
  · have hodd := ls_hasSum_odd hβ0.le hβ1 α
    convert hodd using 1
    · funext t; simp only [ls_ex810q, ls_ex89y2]; split_ifs <;> ring
    · simp only [k]; rw [e2]; field_simp

/-- LS, Exercise 8.10(e), p. 314: under the prices of part (d) the gross interest rate
`q_t/q_{t+1}` is `k/(μβ) > 1/β` from an even to an odd period and `μ/(kβ) < 1/β` from an odd to
an even period; the two-period rate is `1/β²`, as in part (b). -/
theorem exercise_8_10_e {β μ k : ℝ} (hβ0 : 0 < β) (hμ : 0 < μ) (hk : μ < k) (t : ℕ) :
    (t % 2 = 0 → ls_ex810q β μ k t / ls_ex810q β μ k (t + 1) = k / (μ * β) ∧
        1 / β < k / (μ * β)) ∧
      (t % 2 = 1 → ls_ex810q β μ k t / ls_ex810q β μ k (t + 1) = μ / (k * β) ∧
        μ / (k * β) < 1 / β) ∧
      ls_ex810q β μ k t / ls_ex810q β μ k (t + 2) = 1 / β ^ 2 := by
  have hk0 : 0 < k := hμ.trans hk
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · have h' : (t + 1) % 2 = 1 := by omega
    simp only [ls_ex810q, h, h', zero_ne_one, ↓reduceIte]
    refine ⟨by rw [pow_succ]; field_simp, ?_⟩
    rw [div_lt_div_iff₀ hβ0 (by positivity)]; nlinarith
  · have h' : (t + 1) % 2 = 0 := by omega
    simp only [ls_ex810q, h, h', zero_ne_one, ↓reduceIte]
    refine ⟨by rw [pow_succ]; field_simp, ?_⟩
    rw [div_lt_div_iff₀ (by positivity) hβ0]; nlinarith
  · have h' : (t + 2) % 2 = t % 2 := by omega
    simp only [ls_ex810q, h']
    split_ifs <;> (rw [pow_add]; field_simp)

end LS.CompleteMarkets
