/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSelfInsurance.NoBorrowing
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Algebra.Ring.Parity

/-!
# Proposition 1, its converse, and the periodic endowment

Ljungqvist and Sargent (LS), §17.3.1–§17.3.2, pp. 764–767, in the setting of
`LSSelfInsurance.NoBorrowing` (`a₀ = y₀`, `y_t ∈ [0, Y]`, `β ∈ (0, 1)`, `1 + r = β⁻¹`).

* `eq_17_3_9`, `eq_17_3_10`: along an optimal path `∑_j β^j c_{t+j} = a_t + ∑_{j ≥ 1} β^j y_{t+j}`,
  and `= ∑_{j ≥ 0} β^j y_{t+j}` at dates with `a_t = y_t` (the transversality comes from
  `nb_sav_small`).
* **Proposition 1** (`proposition_1`): optimal consumption is nondecreasing, never exceeds
  `x̄ = sup_t x_t`, and converges to `x̄`.
* `nb_jump_is_record`: if consumption jumps at `t + 1`, then `x_{t+1} > x_s` for all `s ≤ t`.
  `nb_record_not_jump`: the converse fails (`β = 1/2`, `y = (1, 0, 4, 4, …)`: `x₁ > x₀` but
  `c₀ = c₁`); the book's "jump dates coincide with the dates at which `x_t` attains new highs"
  (p. 766) holds only in the first direction.
* `nb_weighted_identity`, `nb_no_improve`, `nb_sufficiency`: sufficiency of (a)/(b) plus
  `β^t s_t → 0` for optimality (summation by parts and concavity).
* §17.3.2, `eq_17_3_13`, `nb_periodic_optimal`, `nb_periodic_assets`, `nb_periodic_limit`: the
  periodic endowment `1, 0, 1, 0, …`: `x_even = 1/(1 + β)`, `x_odd = β/(1 + β)`, consumption
  `c̄ = 1/(1 + β)` from date `0` on, and assets alternating between `1` and `1/(1 + β)`.
-/

open Filter Topology

namespace LS.SelfInsurance

variable {u du : ℝ → ℝ}

theorem nb_tail_summable {β Y : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {y : ℕ → ℝ}
    (hy0 : ∀ t, 0 ≤ y t) (hyY : ∀ t, y t ≤ Y) (t : ℕ) :
    Summable fun j => β ^ (j + 1) * y (t + j + 1) := by
  refine ((nl_summable hβ.le hβ1 hy0 hyY (t + 1)).mul_left β).congr fun j => ?_
  rw [pow_succ, show t + 1 + j = t + j + 1 by ring]; ring

theorem nb_debtLimit_split {β Y : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {y : ℕ → ℝ}
    (hy0 : ∀ t, 0 ≤ y t) (hyY : ∀ t, y t ≤ Y) (t : ℕ) :
    nlDebtLimit β y t = y t + ∑' j, β ^ (j + 1) * y (t + j + 1) := by
  unfold nlDebtLimit
  rw [(nl_summable hβ.le hβ1 hy0 hyY t).tsum_eq_zero_add]
  simp only [pow_zero, add_zero, one_mul]
  congr 1

/-- LS, (17.3.9), p. 764: along an optimal path,
`∑_j β^j c_{t+j} = a_t + ∑_{j ≥ 1} β^j y_{t+j}`. -/
theorem eq_17_3_9 (hu : ∀ c, HasDerivAt u (du c) c) (hdu0 : ∀ c, 0 < du c) {β Y a0 : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) {y c : ℕ → ℝ} (hy0 : ∀ t, 0 ≤ y t) (hyY : ∀ t, y t ≤ Y)
    (hopt : nbOptimal β a0 y u c) (t : ℕ) :
    HasSum (fun j => β ^ j * c (t + j))
      (nbAssets β a0 y c t + ∑' j, β ^ (j + 1) * y (t + j + 1)) := by
  set A := nbAssets β a0 y c t
  have hys := nb_tail_summable hβ hβ1 hy0 hyY t
  set Yt := ∑' j, β ^ (j + 1) * y (t + j + 1)
  have hf0 : ∀ j, 0 ≤ β ^ j * c (t + j) := fun j => mul_nonneg (pow_pos hβ j).le (hopt.1 _).1
  have hyj0 : ∀ j, 0 ≤ β ^ (j + 1) * y (t + j + 1) := fun j =>
    mul_nonneg (pow_pos hβ _).le (hy0 _)
  have hpart : ∀ n, ∑ j ∈ Finset.range (n + 1), β ^ j * c (t + j) ≤ A + Yt := fun n => by
    rw [nb_budget_sum hβ a0 y c t n]
    have h1 : ∑ j ∈ Finset.range n, β ^ (j + 1) * y (t + j + 1) ≤ Yt :=
      hys.sum_le_tsum _ (fun j _ => hyj0 j)
    have h2 := mul_nonneg (pow_pos hβ n).le (hopt.1 (t + n)).2
    linarith
  have hcs : Summable fun j => β ^ j * c (t + j) := by
    refine summable_of_sum_range_le hf0 (c := A + Yt) fun n => ?_
    refine le_trans ?_ (hpart n)
    rw [Finset.sum_range_succ]
    linarith [hf0 n]
  set C := ∑' j, β ^ j * c (t + j)
  have hC : Tendsto (fun n => ∑ j ∈ Finset.range (n + 1), β ^ j * c (t + j)) atTop (𝓝 C) :=
    hcs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hg : Tendsto (fun n => β ^ n * nbSav β a0 y c (t + n)) atTop (𝓝 (A + Yt - C)) := by
    have := (tendsto_const_nhds (x := A)).add hys.hasSum.tendsto_sum_nat |>.sub hC
    refine this.congr fun n => ?_
    rw [nb_budget_sum hβ a0 y c t n]; ring
  have hL0 : 0 ≤ A + Yt - C :=
    ge_of_tendsto hg (Eventually.of_forall fun n =>
      mul_nonneg (pow_pos hβ n).le (hopt.1 _).2)
  have hL : A + Yt - C = 0 := by
    by_contra hne
    have hpos : 0 < A + Yt - C := lt_of_le_of_ne hL0 (Ne.symm hne)
    obtain ⟨N, hN⟩ := (eventually_atTop.1 (hg.eventually (lt_mem_nhds (half_lt_self hpos))))
    have hβN : 0 < β ^ N := pow_pos hβ N
    obtain ⟨m, hm, hsm⟩ := nb_sav_small hu hdu0 hβ hopt (t + N)
      (ε := (A + Yt - C) / 2 / β ^ N) (div_pos (half_pos hpos) hβN)
    set n := m - t
    have hn : N ≤ n := by omega
    have hmn : m = t + n := by omega
    have key := hN n hn
    rw [← hmn] at key
    have hk : m - (t + N) = n - N := by omega
    rw [hk] at hsm
    have hpow : β ^ n * (β⁻¹) ^ (n - N) = β ^ N := by
      have e : β ^ n = β ^ N * β ^ (n - N) := by rw [← pow_add]; congr 1; omega
      rw [e, mul_assoc, ← mul_pow, mul_inv_cancel₀ hβ.ne', one_pow, mul_one]
    have h3 : β ^ n * nbSav β a0 y c m < β ^ n * ((A + Yt - C) / 2 / β ^ N * β⁻¹ ^ (n - N)) :=
      mul_lt_mul_of_pos_left hsm (pow_pos hβ n)
    have h4 : β ^ n * ((A + Yt - C) / 2 / β ^ N * β⁻¹ ^ (n - N)) = (A + Yt - C) / 2 := by
      rw [show β ^ n * ((A + Yt - C) / 2 / β ^ N * β⁻¹ ^ (n - N)) =
        (β ^ n * β⁻¹ ^ (n - N)) * ((A + Yt - C) / 2 / β ^ N) by ring, hpow]
      field_simp
    linarith
  have hCeq : C = A + Yt := by linarith
  rw [← hCeq]
  exact hcs.hasSum

/-- LS, (17.3.10), p. 764: at a date with `a_t = y_t` (the constraint bound at `t − 1`),
`∑_j β^j c_{t+j} = ∑_j β^j y_{t+j}`. -/
theorem eq_17_3_10 (hu : ∀ c, HasDerivAt u (du c) c) (hdu0 : ∀ c, 0 < du c) {β Y a0 : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) {y c : ℕ → ℝ} (hy0 : ∀ t, 0 ≤ y t) (hyY : ∀ t, y t ≤ Y)
    (hopt : nbOptimal β a0 y u c) (t : ℕ) (hbind : nbAssets β a0 y c t = y t) :
    HasSum (fun j => β ^ j * c (t + j)) (nlDebtLimit β y t) := by
  have h := eq_17_3_9 hu hdu0 hβ hβ1 hy0 hyY hopt t
  rwa [hbind, ← nb_debtLimit_split hβ hβ1 hy0 hyY t] at h

/-- With `a₀ = y₀`, assets never fall short of current income: `y_t ≤ a_t`. -/
theorem nb_income_le_assets {β : ℝ} (hβ : 0 < β) {y c : ℕ → ℝ}
    (hfeas : nbFeasible β (y 0) y c) (t : ℕ) : y t ≤ nbAssets β (y 0) y c t := by
  cases t with
  | zero => simp [nbAssets, nbSav]
  | succ t =>
    simp only [nbAssets, nbSav]
    have := mul_nonneg (inv_pos.2 hβ).le (hfeas t).2
    linarith

theorem nb_geom_hasSum {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (k : ℝ) :
    HasSum (fun j : ℕ => β ^ j * k) (k / (1 - β)) := by
  have := (hasSum_geometric_of_lt_one hβ.le hβ1).mul_right k
  convert this using 1
  field_simp

/-- At a date with `a_t = y_t`, consumption is at most the annuity value: `c_t ≤ x_t`. -/
theorem nb_cons_le_annuity (hu : ∀ c, HasDerivAt u (du c) c) (hdu : StrictAnti du)
    (hdu0 : ∀ c, 0 < du c) {β Y : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {y c : ℕ → ℝ}
    (hy0 : ∀ t, 0 ≤ y t) (hyY : ∀ t, y t ≤ Y) (hopt : nbOptimal β (y 0) y u c) (t : ℕ)
    (hbind : nbAssets β (y 0) y c t = y t) : c t ≤ nbAnnuity β y t := by
  have hmono : Monotone c := monotone_nat_of_le_succ (nb_cons_mono hu hdu hβ hopt)
  have h := eq_17_3_10 hu hdu0 hβ hβ1 hy0 hyY hopt t hbind
  have hle := hasSum_le (fun j => mul_le_mul_of_nonneg_left (hmono (Nat.le_add_right t j))
    (pow_pos hβ j).le) (nb_geom_hasSum hβ hβ1 (c t)) h
  have h1 : 0 < 1 - β := by linarith
  unfold nbAnnuity
  rw [div_le_iff₀ h1] at hle
  linarith

/-- The annuity values are bounded by `Y`. -/
theorem nb_annuity_le {β Y : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {y : ℕ → ℝ} (hy0 : ∀ t, 0 ≤ y t)
    (hyY : ∀ t, y t ≤ Y) (t : ℕ) : nbAnnuity β y t ≤ Y := by
  have hle := hasSum_le (fun j => mul_le_mul_of_nonneg_left (hyY (t + j)) (pow_pos hβ j).le)
    (nl_summable hβ.le hβ1 hy0 hyY t).hasSum (nb_geom_hasSum hβ hβ1 Y)
  have h1 : 0 < 1 - β := by linarith
  unfold nbAnnuity
  change (1 - β) * ∑' j, β ^ j * y (t + j) ≤ Y
  rw [le_div_iff₀ h1] at hle
  linarith

/-- The last date `t ≤ t₀` with `a_t = y_t` has `c_t = c_{t₀}` (consumption is constant between
binding dates). -/
theorem nb_last_binding (hu : ∀ c, HasDerivAt u (du c) c) (hdu : StrictAnti du) {β : ℝ}
    (hβ : 0 < β) {y c : ℕ → ℝ} (hopt : nbOptimal β (y 0) y u c) (t₀ : ℕ) :
    ∃ t ≤ t₀, nbAssets β (y 0) y c t = y t ∧ c t = c t₀ := by
  induction t₀ with
  | zero => exact ⟨0, le_rfl, by simp [nbAssets, nbSav], rfl⟩
  | succ t₀ ih =>
    by_cases hs : nbSav β (y 0) y c t₀ = 0
    · exact ⟨t₀ + 1, le_rfl, (nb_assets_eq_income_iff hβ _ y c t₀).2 hs, rfl⟩
    · obtain ⟨t, ht, hb, hc⟩ := ih
      have heq : c t₀ = c (t₀ + 1) := by
        rcases (nb_cons_mono hu hdu hβ hopt t₀).lt_or_eq with h | h
        · exact absurd (nb_sav_zero_of_lt hu hdu hβ hopt t₀ h) hs
        · exact h
      exact ⟨t, by omega, hb, hc.trans heq⟩

/-- **Proposition 1** (LS, p. 765). Under the no-borrowing constraint and a known endowment
`y_t ∈ [0, Y]`, optimal consumption is nondecreasing, bounded by `x̄ = sup_t x_t`, and
`c̄ = lim_t c_t = x̄` (17.3.12). -/
theorem proposition_1 (hu : ∀ c, HasDerivAt u (du c) c) (hdu : StrictAnti du)
    (hdu0 : ∀ c, 0 < du c) {β Y : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {y c : ℕ → ℝ}
    (hy0 : ∀ t, 0 ≤ y t) (hyY : ∀ t, y t ≤ Y) (hopt : nbOptimal β (y 0) y u c) :
    Monotone c ∧ (∀ t, c t ≤ ⨆ s, nbAnnuity β y s) ∧
      Tendsto c atTop (𝓝 (⨆ s, nbAnnuity β y s)) := by
  have hmono : Monotone c := monotone_nat_of_le_succ (nb_cons_mono hu hdu hβ hopt)
  have hbx : BddAbove (Set.range (nbAnnuity β y)) :=
    ⟨Y, by rintro _ ⟨s, rfl⟩; exact nb_annuity_le hβ hβ1 hy0 hyY s⟩
  have hle : ∀ t, c t ≤ ⨆ s, nbAnnuity β y s := fun t₀ => by
    obtain ⟨t, -, hb, hc⟩ := nb_last_binding hu hdu hβ hopt t₀
    rw [← hc]
    exact (nb_cons_le_annuity hu hdu hdu0 hβ hβ1 hy0 hyY hopt t hb).trans (le_ciSup hbx t)
  have hbc : BddAbove (Set.range c) := ⟨_, by rintro _ ⟨t, rfl⟩; exact hle t⟩
  have hlim := tendsto_atTop_ciSup hmono hbc
  have heq : (⨆ t, c t) = ⨆ s, nbAnnuity β y s := by
    refine le_antisymm (ciSup_le hle) (ciSup_le fun t => ?_)
    have h := eq_17_3_9 hu hdu0 hβ hβ1 hy0 hyY hopt t
    have h2 := hasSum_le (fun j => mul_le_mul_of_nonneg_left (le_ciSup hbc (t + j))
      (pow_pos hβ j).le) h (nb_geom_hasSum hβ hβ1 (⨆ t, c t))
    have h3 := nb_income_le_assets hβ hopt.1 t
    have h4 := nb_debtLimit_split hβ hβ1 hy0 hyY t
    have h1 : 0 < 1 - β := by linarith
    rw [le_div_iff₀ h1] at h2
    unfold nbAnnuity
    nlinarith
  exact ⟨hmono, hle, heq ▸ hlim⟩

/-- LS, p. 766: every jump date of optimal consumption is a date at which `x_t` attains a new
high: if `c_t < c_{t+1}`, then `x_s < x_{t+1}` for all `s ≤ t`. -/
theorem nb_jump_is_record (hu : ∀ c, HasDerivAt u (du c) c) (hdu : StrictAnti du)
    (hdu0 : ∀ c, 0 < du c) {β Y : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {y c : ℕ → ℝ}
    (hy0 : ∀ t, 0 ≤ y t) (hyY : ∀ t, y t ≤ Y) (hopt : nbOptimal β (y 0) y u c) (t : ℕ)
    (hjump : c t < c (t + 1)) (s : ℕ) (hs : s ≤ t) :
    nbAnnuity β y s < nbAnnuity β y (t + 1) := by
  have hmono : Monotone c := monotone_nat_of_le_succ (nb_cons_mono hu hdu hβ hopt)
  have hsav := nb_sav_zero_of_lt hu hdu hβ hopt t hjump
  have hbind := (nb_assets_eq_income_iff hβ (y 0) y c t).2 hsav
  set k := t + 1 - s with hk
  have hk1 : 1 ≤ k := by omega
  have hsk : s + k = t + 1 := by omega
  have h9 := eq_17_3_9 hu hdu0 hβ hβ1 hy0 hyY hopt s
  have h10 := eq_17_3_10 hu hdu0 hβ hβ1 hy0 hyY hopt (t + 1) hbind
  have hcx := nb_cons_le_annuity hu hdu hdu0 hβ hβ1 hy0 hyY hopt (t + 1) hbind
  -- split the sum from `s` at `k`
  have hsplit := (h9.summable.sum_add_tsum_nat_add k).symm
  rw [h9.tsum_eq] at hsplit
  have htail : ∑' j, β ^ (j + k) * c (s + (j + k)) = β ^ k * nlDebtLimit β y (t + 1) := by
    rw [← h10.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [show s + (j + k) = t + 1 + j by omega, pow_add]; ring
  rw [htail] at hsplit
  have hhead : ∑ j ∈ Finset.range k, β ^ j * c (s + j) ≤
      ∑ j ∈ Finset.range k, β ^ j * c t :=
    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (hmono (by have := Finset.mem_range.1 hj; omega)) (pow_pos hβ j).le
  rw [← Finset.sum_mul, geom_sum_eq (by linarith : β ≠ 1)] at hhead
  have hA := nb_income_le_assets hβ hopt.1 s
  have hD := nb_debtLimit_split hβ hβ1 hy0 hyY s
  have hβk : β ^ k < 1 := pow_lt_one₀ hβ.le hβ1 (by omega)
  have h1 : 0 < 1 - β := by linarith
  have hgeo : (β ^ k - 1) / (β - 1) = (1 - β ^ k) / (1 - β) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [hgeo] at hhead
  -- `(1 − β) D_s ≤ c_t (1 − β^k) + β^k x_{t+1}`
  have hDs : (1 - β) * nlDebtLimit β y s ≤
      c t * (1 - β ^ k) + β ^ k * ((1 - β) * nlDebtLimit β y (t + 1)) := by
    have e1 : nlDebtLimit β y s ≤
        c t * ((1 - β ^ k) / (1 - β)) + β ^ k * nlDebtLimit β y (t + 1) := by linarith
    have e2 := mul_le_mul_of_nonneg_left e1 h1.le
    have e3 : (1 - β) * (c t * ((1 - β ^ k) / (1 - β)) + β ^ k * nlDebtLimit β y (t + 1)) =
        c t * (1 - β ^ k) + β ^ k * ((1 - β) * nlDebtLimit β y (t + 1)) := by
      field_simp
    linarith
  unfold nbAnnuity at hcx ⊢
  have e4 : c t * (1 - β ^ k) < c (t + 1) * (1 - β ^ k) :=
    mul_lt_mul_of_pos_right hjump (by linarith)
  nlinarith

/-- **Summation by parts** for two plans from the same initial assets, with weights `m_t`:
`∑_{t ≤ n} β^t m_t (c'_t − c_t) = ∑_{t<n} β^t (m_{t+1} − m_t) Δ_t − β^n m_n Δ_n`,
`Δ_t = s'_t − s_t`. -/
theorem nb_weighted_identity {β : ℝ} (hβ : β ≠ 0) (a0 : ℝ) (y c c' m : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range (n + 1), β ^ t * m t * (c' t - c t) =
      ∑ t ∈ Finset.range n, β ^ t * (m (t + 1) - m t) *
          (nbSav β a0 y c' t - nbSav β a0 y c t) -
        β ^ n * m n * (nbSav β a0 y c' n - nbSav β a0 y c n) := by
  induction n with
  | zero => simp [nbSav]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hd := nb_sav_diff_succ β a0 y c c' n
    have hc : c' (n + 1) - c (n + 1) = β⁻¹ * (nbSav β a0 y c' n - nbSav β a0 y c n) -
        (nbSav β a0 y c' (n + 1) - nbSav β a0 y c (n + 1)) := by linarith
    rw [hc, pow_succ]
    field_simp
    ring

/-- **Sufficiency** (LS, §17.3.1, the converse of conditions (a)/(b)). Let `c` be feasible with
weights `m_t ≥ 0` nonincreasing, `m_{t+1} < m_t` only when `s_t = 0`, and `β^t s_t → 0`. Then
no feasible `c'` whose utility lies below the tangent lines `u(c_t) + m_t(c'_t − c_t)` improves
on `c`. -/
theorem nb_no_improve {β : ℝ} (hβ : 0 < β) {a0 : ℝ} {y c : ℕ → ℝ}
    (hfeas : nbFeasible β a0 y c) (u : ℝ → ℝ) (m : ℕ → ℝ)
    (hm0 : ∀ t, 0 ≤ m t) (hmanti : ∀ t, m (t + 1) ≤ m t)
    (hbind : ∀ t, m (t + 1) < m t → nbSav β a0 y c t = 0)
    (htv : Tendsto (fun t => β ^ t * nbSav β a0 y c t) atTop (𝓝 0))
    (c' : ℕ → ℝ) (hfeas' : nbFeasible β a0 y c')
    (htan : ∀ t, u (c' t) ≤ u (c t) + m t * (c' t - c t)) : ¬ nbImproves β u c c' := by
  rintro ⟨T, hagree, hlt⟩
  set G := ∑ t ∈ Finset.range T, β ^ t * u (c' t) - ∑ t ∈ Finset.range T, β ^ t * u (c t)
  have hG : 0 < G := by simp only [G]; linarith
  have hm_le : ∀ n, m n ≤ m 0 := fun n => by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (hmanti n).trans ih
  have hbound : ∀ k, G ≤ m 0 * (β ^ (T + k) * nbSav β a0 y c (T + k)) := fun k => by
    have hsplit : ∑ t ∈ Finset.range (T + k + 1), β ^ t * (u (c' t) - u (c t)) = G := by
      rw [show T + k + 1 = T + (k + 1) by ring, Finset.sum_range_add]
      have h0 : ∑ j ∈ Finset.range (k + 1), β ^ (T + j) * (u (c' (T + j)) - u (c (T + j))) =
          0 := Finset.sum_eq_zero fun j _ => by rw [hagree (T + j) (by omega)]; ring
      rw [h0, add_zero]
      simp only [G, mul_sub, Finset.sum_sub_distrib]
    have hle : ∑ t ∈ Finset.range (T + k + 1), β ^ t * (u (c' t) - u (c t)) ≤
        ∑ t ∈ Finset.range (T + k + 1), β ^ t * m t * (c' t - c t) :=
      Finset.sum_le_sum fun t _ => by
        have := mul_le_mul_of_nonneg_left (show u (c' t) - u (c t) ≤ m t * (c' t - c t) by
          linarith [htan t]) (pow_pos hβ t).le
        linarith
    rw [hsplit, nb_weighted_identity hβ.ne' a0 y c c' m] at hle
    have hterm : ∑ t ∈ Finset.range (T + k), β ^ t * (m (t + 1) - m t) *
        (nbSav β a0 y c' t - nbSav β a0 y c t) ≤ 0 :=
      Finset.sum_nonpos fun t _ => by
        rcases (hmanti t).lt_or_eq with h | h
        · rw [hbind t h, sub_zero]
          have := (hfeas' t).2
          have h2 : β ^ t * (m (t + 1) - m t) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (pow_pos hβ t).le (by linarith)
          exact mul_nonpos_of_nonpos_of_nonneg h2 this
        · rw [h, sub_self, mul_zero, zero_mul]
    have hs' := (hfeas' (T + k)).2
    have hpk := pow_pos hβ (T + k)
    have hmk := hm0 (T + k)
    have hmle := hm_le (T + k)
    have hsk := (hfeas (T + k)).2
    have e1 : 0 ≤ β ^ (T + k) * m (T + k) * nbSav β a0 y c' (T + k) :=
      mul_nonneg (mul_nonneg hpk.le hmk) hs'
    have e2 : β ^ (T + k) * m (T + k) * nbSav β a0 y c (T + k) ≤
        m 0 * (β ^ (T + k) * nbSav β a0 y c (T + k)) := by
      have := mul_le_mul_of_nonneg_right hmle (mul_nonneg hpk.le hsk)
      linarith
    nlinarith
  have hlim : Tendsto (fun k => m 0 * (β ^ (T + k) * nbSav β a0 y c (T + k))) atTop
      (𝓝 (m 0 * 0)) := (htv.comp (tendsto_add_atTop_nat T)).const_mul _ |>.congr fun k => by
        simp [Function.comp_apply, add_comm]
  rw [mul_zero] at hlim
  have := ge_of_tendsto hlim (Eventually.of_forall hbound)
  linarith

end LS.SelfInsurance
