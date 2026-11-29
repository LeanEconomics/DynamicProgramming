/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCreditCurrency.MonetaryEconomy

/-!
# A model of commodity money

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §28.10, pp. 1196-1199.

Silver has a gross return of one and trades abroad at `v` goods per unit; even agents start with
`S` units. In units of goods, silver holdings are `a_t = vm_t` and initial wealth is `W = vS`,
so each household solves the saving problem with `R = 1` and `a_t ≥ 0`.

* `eq_28_10_1`: adding the budgets, `c^o_t + c^e_t = 1 + v(S_{t-1} - S_t)`.
* `commodity_odd_optimal`: the odd agents' allocation is `(c₀, 1 - c₀, ...)` with `c₀` from
  (28.4.4).
* `commodity_case1`: if `u'(vS) ≥ βu'(c₀)` the even agents consume `vS` at `t = 0`, selling all
  their silver, and then `(c₀, 1 - c₀, ...)`; `commodity_case1_exports`: net exports of silver at
  `t = 0` are `S - (1 - c₀)/v`.
* `eq_28_10_2`: on the run-down path `u'(c_{t-1}) = βu'(c_t)` forces `c_t < c_{t-1}`;
  `eq_28_10_3`: nonnegative carry-over gives `∑_{t ≤ T} c_t ≤ vS + (T + 1)/2` (`T` odd) or
  `vS + T/2` (`T` even); `fn_8_zero_holdings_even`: the even agent can end a run-down only on an
  even date.
* `commodity_case2`: if `u'(vS) < βu'(c₀)` there is an equilibrium: an even horizon `T ≥ 2`, a
  strictly decreasing run-down `c_0 > ... > c_T` with `u'(c_{t-1}) = βu'(c_t)` and holdings
  positive or zero, the silver exhausted at `T`, glued to the tail `(c₀, 1 - c₀, ...)` from the
  odd date `T + 1`. The horizon is found as the **smallest** even `T` at which the Euler
  inequality `u'(c_T) ≥ βu'(c₀)` holds; the nonnegativity of holdings then follows, so this `T`
  is also the largest horizon satisfying (28.10.2)-(28.10.3) with nonnegative carry-over, as the
  book says.
* `definition_6_exists`: a competitive equilibrium (Definition 6) exists for every `S > 0`.
* `fiat_virtue`: §28.10.2, the fiat-money equilibrium, which adds `1 - c₀` to the even agents'
  time-0 wealth, makes even agents strictly better off and odd agents no worse off.

The run-down consumptions are defined through the inverse `Utility.duInv` of marginal utility,
which is proved continuous (`Utility.duInv_continuousAt`).
-/

open Filter Topology

namespace LS.CreditCurrency

namespace Utility

variable (U : Utility)

/-- The Inada condition and continuity: every `y ≥ u'(x)` is a marginal utility `u'(c)` with
`0 < c ≤ x`. -/
theorem exists_du_eq {x y : ℝ} (hx : 0 < x) (hy : U.du x ≤ y) :
    ∃ c, 0 < c ∧ c ≤ x ∧ U.du c = y := by
  obtain ⟨a, ha0, hax, ha⟩ := U.exists_du_gt hx y
  have hcont : ContinuousOn U.du (Set.Icc a x) :=
    U.du_cont.mono fun c hc => Set.mem_Ioi.2 (lt_of_lt_of_le ha0 hc.1)
  obtain ⟨c, hc, hcy⟩ := intermediate_value_Icc' hax hcont ⟨hy, ha.le⟩
  exact ⟨c, lt_of_lt_of_le ha0 hc.1, hc.2, hcy⟩

open Classical in
/-- The inverse of marginal utility (`1` off its range). -/
noncomputable def duInv (y : ℝ) : ℝ := if h : ∃ c, 0 < c ∧ U.du c = y then h.choose else 1

/-- `duInv` inverts `u'` on its range. -/
theorem duInv_spec {y : ℝ} (h : ∃ c, 0 < c ∧ U.du c = y) :
    0 < U.duInv y ∧ U.du (U.duInv y) = y := by
  have e : U.duInv y = h.choose := by unfold duInv; simp [h]
  rw [e]
  exact h.choose_spec

/-- `duInv (u'(c)) = c`. -/
theorem duInv_du {c : ℝ} (hc : 0 < c) : U.duInv (U.du c) = c := by
  have h := U.duInv_spec ⟨c, hc, rfl⟩
  exact U.du_inj h.1 hc h.2

/-- `duInv` is continuous at every marginal utility `u'(c)`, `c > 0`. -/
theorem duInv_continuousAt {c : ℝ} (hc : 0 < c) : ContinuousAt U.duInv (U.du c) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set e := min ε (c / 2) with he
  have he0 : 0 < e := lt_min hε (by linarith)
  have hec : e < c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hlo : 0 < c - e := by linarith
  have h1 := U.du_lt hlo (by linarith : c - e < c)
  have h2 := U.du_lt hc (by linarith : c < c + e)
  refine ⟨min (U.du (c - e) - U.du c) (U.du c - U.du (c + e)), lt_min (by linarith)
    (by linarith), fun {y} hy => ?_⟩
  rw [Real.dist_eq, abs_lt] at hy
  have m1 := min_le_left (U.du (c - e) - U.du c) (U.du c - U.du (c + e))
  have m2 := min_le_right (U.du (c - e) - U.du c) (U.du c - U.du (c + e))
  have hy1 : y < U.du (c - e) := by linarith [hy.2]
  have hy2 : U.du (c + e) < y := by linarith [hy.1]
  obtain ⟨c', hc', -, hc'y⟩ := U.exists_du_eq (by linarith : 0 < c + e) hy2.le
  obtain ⟨hp, hpy⟩ := U.duInv_spec ⟨c', hc', hc'y⟩
  rw [U.duInv_du hc, Real.dist_eq, abs_lt]
  have a1 : c - e < U.duInv y := by
    by_contra h
    have := U.du_le hp (not_lt.1 h)
    linarith
  have a2 : U.duInv y < c + e := by
    by_contra h
    have := U.du_le (by linarith) (not_lt.1 h)
    linarith
  constructor <;> linarith [min_le_left ε (c / 2)]

/-- The Euler path from `x`: `chi t x` solves `u'(chi t x) = u'(x)/β^t`. -/
noncomputable def chi (β : ℝ) (t : ℕ) (x : ℝ) : ℝ := U.duInv (U.du x / β ^ t)

variable {β : ℝ}

/-- `chi t x > 0`, `chi t x ≤ x` and `u'(chi t x) = u'(x)/β^t`. -/
theorem chi_spec (h0 : 0 < β) (h1 : β ≤ 1) {x : ℝ} (hx : 0 < x) (t : ℕ) :
    0 < U.chi β t x ∧ U.chi β t x ≤ x ∧ U.du (U.chi β t x) = U.du x / β ^ t := by
  have hb : 0 < β ^ t := pow_pos h0 t
  have hb1 : β ^ t ≤ 1 := pow_le_one₀ h0.le h1
  have hge : U.du x ≤ U.du x / β ^ t := by
    rw [le_div_iff₀ hb]
    have := U.du_pos x hx
    nlinarith
  obtain ⟨c, hc, hcx, hcy⟩ := U.exists_du_eq hx hge
  obtain ⟨hp, hpy⟩ := U.duInv_spec ⟨c, hc, hcy⟩
  refine ⟨hp, ?_, hpy⟩
  have := U.du_inj hp hc (hpy.trans hcy.symm)
  unfold chi
  rw [this]
  exact hcx

/-- `chi 0 x = x`. -/
theorem chi_zero {x : ℝ} (hx : 0 < x) : U.chi β 0 x = x := by
  unfold chi
  rw [pow_zero, div_one, U.duInv_du hx]

/-- The Euler equation along the path: `β u'(chi (t+1) x) = u'(chi t x)`. -/
theorem chi_euler (h0 : 0 < β) (h1 : β ≤ 1) {x : ℝ} (hx : 0 < x) (t : ℕ) :
    β * U.du (U.chi β (t + 1) x) = U.du (U.chi β t x) := by
  rw [(U.chi_spec h0 h1 hx (t + 1)).2.2, (U.chi_spec h0 h1 hx t).2.2, pow_succ]
  field_simp

/-- The path is strictly decreasing in `t` when `β < 1`. -/
theorem chi_succ_lt (h0 : 0 < β) (h1 : β < 1) {x : ℝ} (hx : 0 < x) (t : ℕ) :
    U.chi β (t + 1) x < U.chi β t x := by
  have e := U.chi_euler h0 h1.le hx t
  have p1 := U.chi_spec h0 h1.le hx (t + 1)
  have p0 := U.chi_spec h0 h1.le hx t
  have hd := U.du_pos _ p1.1
  rw [← U.du_lt_iff p0.1 p1.1]
  nlinarith

/-- The path is decreasing in `t`. -/
theorem chi_anti (h0 : 0 < β) (h1 : β < 1) {x : ℝ} (hx : 0 < x) {s t : ℕ} (hst : s ≤ t) :
    U.chi β t x ≤ U.chi β s x := by
  induction t with
  | zero => rw [Nat.le_zero.1 hst]
  | succ t ih =>
    rcases Nat.lt_or_ge s (t + 1) with h | h
    · exact (U.chi_succ_lt h0 h1 hx t).le.trans (ih (by omega))
    · rw [show s = t + 1 by omega]

/-- The path is strictly increasing in the starting point. -/
theorem chi_lt (h0 : 0 < β) (h1 : β ≤ 1) {x x' : ℝ} (hx : 0 < x) (hxx : x < x') (t : ℕ) :
    U.chi β t x < U.chi β t x' := by
  have p := U.chi_spec h0 h1 hx t
  have p' := U.chi_spec h0 h1 (by linarith : 0 < x') t
  rw [← U.du_lt_iff p'.1 p.1, p.2.2, p'.2.2]
  exact div_lt_div_of_pos_right (U.du_lt hx hxx) (pow_pos h0 t)

/-- The path is continuous in the starting point. -/
theorem chi_continuousOn (h0 : 0 < β) (h1 : β ≤ 1) (t : ℕ) :
    ContinuousOn (U.chi β t) (Set.Ioi 0) := by
  intro x hx
  have hx' : 0 < x := hx
  have p := U.chi_spec h0 h1 hx' t
  have hin : ContinuousAt (fun x => U.du x / β ^ t) x :=
    ((U.du_cont x hx).continuousAt (Ioi_mem_nhds hx')).div_const _
  have hout : ContinuousAt U.duInv (U.du x / β ^ t) := by
    rw [← p.2.2]; exact U.duInv_continuousAt p.1
  have hc := ContinuousAt.comp (f := fun x => U.du x / β ^ t) hout hin
  exact hc.continuousWithinAt

end Utility

variable (U : Utility) {β : ℝ}

/-- LS, (28.10.1), p. 1197: adding the budgets of an odd and an even agent at equality,
`c^o_t + c^e_t = 1 + v(S_{t-1} - S_t)` with `S_t = m^o_t + m^e_t`. -/
theorem eq_28_10_1 {co ce yo' ye' mo me mo1 me1 v : ℝ} (hy : yo' + ye' = 1)
    (ho : co + mo * v = yo' + mo1 * v) (he : ce + me * v = ye' + me1 * v) :
    co + ce = 1 + v * ((mo1 + me1) - (mo + me)) := by linarith

/-- LS, p. 1197: the odd agents' optimal plan with silver at gross return one is
`(c₀, 1 - c₀, ...)`, holding `1 - c₀` (in goods) from even to odd dates. -/
theorem commodity_odd_optimal (h0 : 0 < β) (h1 : β < 1) {c₀ : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    (hc : U.du c₀ = β * U.du (1 - c₀)) :
    Optimal U β yo (fun _ => 1) (fun _ => 0) 0 (per2 c₀ (1 - c₀)) (per2 (1 - c₀) 0) := by
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos (1 - c₀) (by linarith)
  unfold yo
  exact per2_optimal U h0.le h1 hc0 (by linarith) (by linarith) le_rfl (by ring) (by ring)
    (by ring) (by nlinarith) (fun _ => by linarith) (by nlinarith)
    (fun h => absurd h (lt_irrefl 0))

/-- LS, Definition 6, p. 1197 (holdings in goods, `a_t = vm_t`, initial wealth `W = vS`): an
allocation and nonnegative silver holdings that solve both agents' problems. -/
def Definition6 (U : Utility) (β W : ℝ) (co ce ao ae : ℕ → ℝ) : Prop :=
  Optimal U β yo (fun _ => 1) (fun _ => 0) 0 co ao ∧
    Optimal U β ye (fun _ => 1) (fun _ => 0) W ce ae

/-- The total endowment of the even agent over `[0, 2k]` is `k`. -/
theorem sum_ye_even (k : ℕ) : ∑ s ∈ Finset.range (2 * k + 1), ye s = k := by
  induction k with
  | zero => simp [ye]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    simp only [ye, per2_two_mul_add_one, show 2 * k + 1 + 1 = 2 * (k + 1) by ring,
      per2_two_mul]
    push_cast
    ring

/-- The total endowment of the even agent over `[0, T]` is `(T + 1)/2` (natural division). -/
theorem sum_ye (T : ℕ) : ∑ s ∈ Finset.range (T + 1), ye s = ((T + 1) / 2 : ℕ) := by
  rcases Nat.even_or_odd T with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    rw [show k + k + 1 = 2 * k + 1 by ring, sum_ye_even]
    congr 1
    omega
  · subst hk
    rw [Finset.sum_range_succ, show 2 * k + 1 = 2 * k + 1 by rfl, sum_ye_even]
    simp only [ye, per2_two_mul_add_one]
    rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    push_cast
    ring

/-- LS, (28.10.2), p. 1198: on the run-down path `u'(c_{t-1}) = βu'(c_t)` with `β < 1` forces
`c_t < c_{t-1}`. -/
theorem eq_28_10_2 (h1 : β < 1) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (h : U.du c = β * U.du c') : c' < c := by
  have := U.du_pos c' hc'
  rw [← U.du_lt_iff hc hc']
  nlinarith

/-- LS, (28.10.3), p. 1198: if the even agent carries nonnegative silver through `T`, then
`∑_{t ≤ T} c_t ≤ vS + (T + 1)/2` for odd `T` and `≤ vS + T/2` for even `T`. -/
theorem eq_28_10_3 {W : ℝ} {c a : ℕ → ℝ} (hf : Feasible ye (fun _ => 1) (fun _ => 0) W c a)
    (T : ℕ) : ∑ t ∈ Finset.range (T + 1), c t ≤ W + ((T + 1) / 2 : ℕ) ∧
      (Odd T → ∑ t ∈ Finset.range (T + 1), c t ≤ W + ((T + 1 : ℝ) / 2)) ∧
      (Even T → ∑ t ∈ Finset.range (T + 1), c t ≤ W + ((T : ℝ) / 2)) := by
  have key : ∀ T, ∑ t ∈ Finset.range (T + 1), c t + a T ≤
      W + ∑ t ∈ Finset.range (T + 1), ye t := by
    intro T
    induction T with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      have := hf.2.2.1; linarith
    | succ T ih =>
      rw [Finset.sum_range_succ c (T + 1), Finset.sum_range_succ ye (T + 1)]
      have := hf.2.2.2 T; simp only [one_mul] at this; linarith
  have h1 : ∑ t ∈ Finset.range (T + 1), c t ≤ W + ((T + 1) / 2 : ℕ) := by
    have h0 : 0 ≤ a T := hf.2.1 T
    have := key T; rw [sum_ye] at this; linarith
  refine ⟨h1, fun ho => ?_, fun he => ?_⟩
  · obtain ⟨k, hk⟩ := ho
    have : ((T + 1) / 2 : ℕ) = ((T + 1 : ℝ) / 2) := by
      rw [hk, show (2 * k + 1 + 1) / 2 = k + 1 by omega]; push_cast; ring
    rw [← this]; exact h1
  · obtain ⟨k, hk⟩ := he
    have : ((T + 1) / 2 : ℕ) = ((T : ℝ) / 2) := by
      rw [hk, show (k + k + 1) / 2 = k by omega]; push_cast; ring
    rw [← this]; exact h1

/-- LS, footnote 8, p. 1198: the even agent can hold zero silver only at the end of an even
date: holding zero at an odd date `t` would leave nothing to consume at the even date `t + 1`,
where the endowment is zero. So the run-down horizon is even. -/
theorem fn_8_zero_holdings_even {W : ℝ} {c a : ℕ → ℝ}
    (hf : Feasible ye (fun _ => 1) (fun _ => 0) W c a) {t : ℕ} (ht : a t = 0) : Even t := by
  by_contra h
  have hodd := Nat.not_even_iff_odd.1 h
  have hb := hf.2.2.2 t
  have hy : ye (t + 1) = 0 := by
    unfold ye; rw [per2_succ]; unfold per2; simp [Nat.not_even_iff_odd.2 hodd]
  rw [hy, ht] at hb
  have h0 : 0 ≤ a (t + 1) := hf.2.1 (t + 1)
  have h1 : 0 < c (t + 1) := hf.1 (t + 1)
  have hb' : c (t + 1) + a (t + 1) ≤ 0 + 1 * 0 := hb
  linarith

/-- LS, p. 1198, case `u'(vS) ≥ βu'(c₀)`: the even agents' plan `(vS, c₀, 1 - c₀, c₀, ...)`,
selling all silver at `t = 0`, is optimal. -/
theorem commodity_case1 (h0 : 0 < β) (h1 : β < 1) {c₀ W : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    (hc : U.du c₀ = β * U.du (1 - c₀)) (hW : 0 < W) (hcase : β * U.du c₀ ≤ U.du W) :
    Optimal U β ye (fun _ => 1) (fun _ => 0) W (Function.update (per2 (1 - c₀) c₀) 0 W)
      (per2 0 (1 - c₀)) := by
  have hc1' : 0 < 1 - c₀ := by linarith
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos (1 - c₀) hc1'
  set c := Function.update (per2 (1 - c₀) c₀) 0 W with hcdef
  have hcs : ∀ t, c (t + 1) = per2 (1 - c₀) c₀ (t + 1) := fun t => by
    rw [hcdef, Function.update_of_ne (by omega)]
  have hc0' : c 0 = W := by rw [hcdef, Function.update_self]
  have hpos : ∀ t, 0 < c t := fun t => by
    rcases t with _ | t
    · rw [hc0']; exact hW
    · rw [hcs]; unfold per2; split_ifs <;> assumption
  have hstep : ∀ t, c (t + 1) + per2 0 (1 - c₀) (t + 1) = ye (t + 1) + 1 * per2 0 (1 - c₀) t := by
    intro t; rw [hcs]; unfold ye; simp only [per2_succ, one_mul]; unfold per2
    split_ifs <;> ring
  have hf : Feasible ye (fun _ => 1) (fun _ => 0) W c (per2 0 (1 - c₀)) :=
    ⟨hpos, fun t => by dsimp only; unfold per2; split_ifs <;> linarith,
      by rw [hc0']; simp [ye], fun t => (hstep t).le⟩
  have hs : Summable (disc U β c) := by
    have h := (hasSum_disc_per2 U h0.le h1 (1 - c₀) c₀).update 0 (β ^ 0 * U.u W)
    refine h.summable.congr fun t => ?_
    rcases t with _ | t
    · simp [disc, hc0']
    · rw [Function.update_of_ne (by omega)]; simp only [disc, hcs]
  refine hh_optimal_of_euler U h0.le hf (by rw [hc0']; simp [ye]) hstep (fun t => ?_)
    (fun t ht => ?_) ?_ hs
  · rcases t with _ | t
    · rw [hc0', hcs, per2_succ, per2_zero, mul_one]; exact hcase
    · rw [hcs, hcs]; simp only [per2_succ, mul_one]; unfold per2
      split_ifs
      · linarith
      · nlinarith
  · rcases t with _ | t
    · simp [per2] at ht
    · rw [hcs, hcs]
      simp only [per2_succ, mul_one] at ht ⊢
      unfold per2 at ht ⊢
      split_ifs at ht ⊢ with h
      · linarith
      · simp at ht
  · refine tvc_of_bounded h0.le h1 (K := |U.du c₀ * (1 - c₀)|) fun t => ?_
    rcases t with _ | t
    · simp only [per2_zero, sub_self, mul_zero, abs_zero, abs_mul]; positivity
    · rw [hcs]; simp only [per2_succ]; unfold per2
      split_ifs
      · simp
      · simp only [sub_self, mul_zero, abs_zero, abs_mul]; positivity

/-- The run-down consumption over `[0, 2k]` along the Euler path from `x`. -/
noncomputable def runSum (U : Utility) (β : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ t ∈ Finset.range (2 * k + 1), U.chi β t x

/-- For every `k` some starting point `x` spends exactly `W + k` over `[0, 2k]`. -/
theorem runSum_root (h0 : 0 < β) (h1 : β < 1) {W : ℝ} (hW : 0 < W) (k : ℕ) :
    ∃ x, 0 < x ∧ runSum U β k x = W + k := by
  set τ := W + k with hτ
  have hτ0 : 0 < τ := by positivity
  have hn : (0 : ℝ) < 2 * k + 2 := by positivity
  set lo := τ / (2 * k + 2) with hlo
  have hlo0 : 0 < lo := by positivity
  have hloτ : lo ≤ τ := by
    rw [hlo, div_le_iff₀ hn]; nlinarith
  have hcont : ContinuousOn (runSum U β k) (Set.Icc lo τ) := by
    unfold runSum
    exact continuousOn_finsetSum _ fun t _ => (U.chi_continuousOn h0 h1.le t).mono
      fun x hx => Set.mem_Ioi.2 (lt_of_lt_of_le hlo0 hx.1)
  have hup : τ ≤ runSum U β k τ := by
    unfold runSum
    have := Finset.single_le_sum (s := Finset.range (2 * k + 1)) (f := fun t => U.chi β t τ)
      (fun t _ => (U.chi_spec h0 h1.le hτ0 t).1.le) (Finset.mem_range.2 (by omega : 0 < 2 * k + 1))
    simp only [U.chi_zero hτ0] at this
    exact this
  have hdown : runSum U β k lo ≤ τ := by
    unfold runSum
    have : ∑ t ∈ Finset.range (2 * k + 1), U.chi β t lo ≤
        ∑ t ∈ Finset.range (2 * k + 1), lo :=
      Finset.sum_le_sum fun t _ => (U.chi_spec h0 h1.le hlo0 t).2.1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    have h2 : ((2 * k + 1 : ℕ) : ℝ) * lo ≤ τ := by
      rw [hlo]; push_cast; rw [mul_div_assoc', div_le_iff₀ hn]; nlinarith
    linarith
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc hloτ hcont ⟨hdown, hup⟩
  exact ⟨x, lt_of_lt_of_le hlo0 hx.1, hxe⟩

/-- Splitting the last two dates off a run-down sum. -/
theorem runSum_succ (k : ℕ) (x : ℝ) :
    runSum U β (k + 1) x = runSum U β k x + U.chi β (2 * k + 1) x + U.chi β (2 * k + 2) x := by
  unfold runSum
  rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
    Finset.sum_range_succ]

/-- A pair `(y, z)` with `u'(y) = βu'(z)` and `y + z > 1` has `z > 1 - c₀`. -/
theorem pair_gt {c₀ y z : ℝ} (hc0 : 0 < c₀) (hc : U.du c₀ = β * U.du (1 - c₀))
    (h0 : 0 < β) (hz : 0 < z) (hyz : U.du y = β * U.du z) (hs : 1 < y + z) :
    1 - c₀ < z := by
  by_contra h
  have a1 : U.du (1 - c₀) ≤ U.du z := U.du_le hz (not_lt.1 h)
  have a2 : U.du c₀ ≤ U.du y := by rw [hc, hyz]; exact mul_le_mul_of_nonneg_left a1 h0.le
  have a3 : y ≤ c₀ := by
    by_contra h'
    exact absurd (U.du_lt hc0 (not_le.1 h')) (not_lt.2 a2)
  linarith

/-- The glued consumption plan: the run-down `chi t x` up to `T`, then `(c₀, 1 - c₀, ...)` from
the odd date `T + 1`. -/
noncomputable def gluedC (U : Utility) (β c₀ x : ℝ) (T t : ℕ) : ℝ :=
  if t ≤ T then U.chi β t x else per2 (1 - c₀) c₀ t

/-- The run-down holdings `W + ∑_{s ≤ t} y_s - ∑_{s ≤ t} c_s` up to `T`, then the tail. -/
noncomputable def gluedA (U : Utility) (β c₀ W x : ℝ) (T t : ℕ) : ℝ :=
  if t ≤ T then W + ∑ s ∈ Finset.range (t + 1), ye s - ∑ s ∈ Finset.range (t + 1), U.chi β s x
  else per2 0 (1 - c₀) t

/-- The run-down holdings are nonnegative when the terminal pair sums to at least one. -/
theorem glued_holdings_nonneg (h0 : 0 < β) (h1 : β < 1) {W x : ℝ} (hx : 0 < x) {K : ℕ}
    (hK : 1 ≤ K) (hsum : runSum U β K x = W + K)
    (hpair : 1 ≤ U.chi β (2 * K - 1) x + U.chi β (2 * K) x) :
    ∀ t ≤ 2 * K, 0 ≤ W + ∑ s ∈ Finset.range (t + 1), ye s -
      ∑ s ∈ Finset.range (t + 1), U.chi β s x := by
  set A : ℕ → ℝ := fun t => W + ∑ s ∈ Finset.range (t + 1), ye s -
    ∑ s ∈ Finset.range (t + 1), U.chi β s x with hA
  have hback : ∀ t, A t = A (t + 1) + U.chi β (t + 1) x - ye (t + 1) := by
    intro t; simp only [hA]; rw [Finset.sum_range_succ ye (t + 1),
      Finset.sum_range_succ (fun s => U.chi β s x) (t + 1)]; ring
  have hAT : A (2 * K) = 0 := by
    simp only [hA]; rw [sum_ye_even]; unfold runSum at hsum; rw [hsum]; ring
  have yodd : ∀ m, ye (2 * m + 1) = 1 := fun m => by simp [ye, per2_two_mul_add_one]
  have yeven : ∀ m, ye (2 * m + 2) = 0 := fun m => by
    simp only [ye, show 2 * m + 2 = 2 * (m + 1) by ring, per2_two_mul]
  have heven : ∀ i ≤ K, 0 ≤ A (2 * (K - i)) := by
    intro i
    induction i with
    | zero => intro _; rw [Nat.sub_zero, hAT]
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      set m := K - i - 1 with hm
      have e1 : 2 * (K - (i + 1)) = 2 * m := by omega
      have e2 : 2 * (K - i) = 2 * m + 2 := by omega
      rw [e2] at ih'
      rw [e1, hback (2 * m), hback (2 * m + 1), yodd, show 2 * m + 1 + 1 = 2 * m + 2 by ring,
        yeven]
      have c1 : U.chi β (2 * K) x ≤ U.chi β (2 * m + 2) x := U.chi_anti h0 h1 hx (by omega)
      have c2 : U.chi β (2 * K - 1) x ≤ U.chi β (2 * m + 1) x := U.chi_anti h0 h1 hx (by omega)
      linarith
  intro t ht
  rcases Nat.even_or_odd t with ⟨m, hm⟩ | ⟨m, hm⟩
  · have := heven (K - m) (by omega)
    rwa [show 2 * (K - (K - m)) = t by omega] at this
  · have := heven (K - m - 1) (by omega)
    rw [show 2 * (K - (K - m - 1)) = 2 * m + 2 by omega] at this
    have hp := (U.chi_spec h0 h1.le hx (2 * m + 2)).1
    change 0 ≤ A t
    rw [hm, hback (2 * m + 1), show 2 * m + 1 + 1 = 2 * m + 2 by ring, yeven]
    linarith

/-- LS, pp. 1198-1199 (verification): a run-down from `x` over an even horizon `T = 2K ≥ 2` that
spends `W + K`, ends with `c_T ≥ 1 - c₀` and satisfies the Euler inequality
`u'(c_T) ≥ βu'(c₀)`, glued to the tail `(c₀, 1 - c₀, ...)` from `T + 1`, is optimal for the even
agent. -/
theorem glued_optimal (h0 : 0 < β) (h1 : β < 1) {c₀ W x : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    (hc : U.du c₀ = β * U.du (1 - c₀)) (hx : 0 < x) {K : ℕ} (hK : 1 ≤ K)
    (hsum : runSum U β K x = W + K) (hend : 1 - c₀ ≤ U.chi β (2 * K) x)
    (heul : β * U.du c₀ ≤ U.du (U.chi β (2 * K) x)) :
    Optimal U β ye (fun _ => 1) (fun _ => 0) W (gluedC U β c₀ x (2 * K))
      (gluedA U β c₀ W x (2 * K)) := by
  set T := 2 * K with hT
  have hc1' : 0 < 1 - c₀ := by linarith
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos (1 - c₀) hc1'
  have hspec := fun t => U.chi_spec h0 h1.le hx t
  -- the terminal pair
  have hpenult : c₀ ≤ U.chi β (T - 1) x := by
    have e := U.chi_euler h0 h1.le hx (T - 1)
    rw [show T - 1 + 1 = T by omega] at e
    have a1 : U.du (U.chi β T x) ≤ U.du (1 - c₀) := U.du_le hc1' hend
    have a2 : U.du (U.chi β (T - 1) x) ≤ U.du c₀ := by
      rw [← e, hc]; exact mul_le_mul_of_nonneg_left a1 h0.le
    by_contra h
    exact absurd (U.du_lt (hspec _).1 (not_le.1 h)) (not_lt.2 a2)
  have hnn := glued_holdings_nonneg U h0 h1 hx hK hsum (by linarith)
  have hcl : ∀ t, t ≤ T → gluedC U β c₀ x T t = U.chi β t x := fun t ht => by
    unfold gluedC; simp only [ht, ↓reduceIte]
  have hcg : ∀ t, T < t → gluedC U β c₀ x T t = per2 (1 - c₀) c₀ t := fun t ht => by
    unfold gluedC; simp only [show ¬ t ≤ T by omega, ↓reduceIte]
  have hal : ∀ t, t ≤ T → gluedA U β c₀ W x T t = W + ∑ s ∈ Finset.range (t + 1), ye s -
      ∑ s ∈ Finset.range (t + 1), U.chi β s x := fun t ht => by
    unfold gluedA; simp only [ht, ↓reduceIte]
  have hag : ∀ t, T < t → gluedA U β c₀ W x T t = per2 0 (1 - c₀) t := fun t ht => by
    unfold gluedA; simp only [show ¬ t ≤ T by omega, ↓reduceIte]
  have hAT : gluedA U β c₀ W x T T = 0 := by
    rw [hal T le_rfl, sum_ye_even]; unfold runSum at hsum; rw [hsum]; ring
  have hTodd : ¬ Even (T + 1) := by rw [hT]; exact Nat.not_even_iff_odd.2 (odd_two_mul_add_one K)
  have hpos : ∀ t, 0 < gluedC U β c₀ x T t := fun t => by
    rcases le_or_gt t T with h | h
    · rw [hcl t h]; exact (hspec t).1
    · rw [hcg t h]; unfold per2; split_ifs <;> assumption
  have hann : ∀ t, (fun _ => (0 : ℝ)) t ≤ gluedA U β c₀ W x T t := fun t => by
    change 0 ≤ _
    rcases le_or_gt t T with h | h
    · rw [hal t h]; exact hnn t h
    · rw [hag t h]; unfold per2; split_ifs <;> linarith
  have hb0 : gluedC U β c₀ x T 0 + gluedA U β c₀ W x T 0 = ye 0 + W := by
    rw [hcl 0 (by omega), hal 0 (by omega)]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    ring
  have hstep : ∀ t, gluedC U β c₀ x T (t + 1) + gluedA U β c₀ W x T (t + 1) =
      ye (t + 1) + 1 * gluedA U β c₀ W x T t := by
    intro t
    rcases lt_trichotomy (t + 1) (T + 1) with h | h | h
    · rw [hcl (t + 1) (by omega), hal (t + 1) (by omega), hal t (by omega),
        Finset.sum_range_succ ye (t + 1), Finset.sum_range_succ (fun s => U.chi β s x) (t + 1)]
      ring
    · have ht : t = T := by omega
      rw [ht, hcg (T + 1) (by omega), hag (T + 1) (by omega), hAT]
      simp only [per2, ye, hTodd, ↓reduceIte]
      ring
    · rw [hcg (t + 1) (by omega), hag (t + 1) (by omega), hag t (by omega)]
      unfold ye; simp only [per2_succ, one_mul]; unfold per2; split_ifs <;> ring
  have heu : ∀ t, β * 1 * U.du (gluedC U β c₀ x T (t + 1)) ≤ U.du (gluedC U β c₀ x T t) := by
    intro t
    rcases lt_trichotomy (t + 1) (T + 1) with h | h | h
    · rw [hcl (t + 1) (by omega), hcl t (by omega), mul_one, U.chi_euler h0 h1.le hx t]
    · have ht : t = T := by omega
      rw [ht, hcg (T + 1) (by omega), hcl T le_rfl, mul_one]
      simp only [per2, hTodd, ↓reduceIte]
      exact heul
    · rw [hcg (t + 1) (by omega), hcg t (by omega), mul_one]
      simp only [per2_succ]; unfold per2
      split_ifs <;> nlinarith
  have hcs : ∀ t, (fun _ => (0 : ℝ)) t < gluedA U β c₀ W x T t →
      β * 1 * U.du (gluedC U β c₀ x T (t + 1)) = U.du (gluedC U β c₀ x T t) := by
    intro t ht
    rcases lt_trichotomy (t + 1) (T + 1) with h | h | h
    · rw [hcl (t + 1) (by omega), hcl t (by omega), mul_one, U.chi_euler h0 h1.le hx t]
    · have htT : t = T := by omega
      rw [htT, hAT] at ht; exact absurd ht (lt_irrefl 0)
    · rw [hag t (by omega)] at ht
      rw [hcg (t + 1) (by omega), hcg t (by omega), mul_one]
      simp only [per2_succ]
      unfold per2 at ht ⊢
      split_ifs at ht ⊢ with hh
      · simp at ht
      · linarith
  have htvc : Tendsto (fun t => β ^ t * (U.du (gluedC U β c₀ x T t) *
      (gluedA U β c₀ W x T t - (fun _ => (0 : ℝ)) t))) atTop (𝓝 0) := by
    set F : ℕ → ℝ := fun s => |U.du (gluedC U β c₀ x T s) *
      (gluedA U β c₀ W x T s - (fun _ => (0 : ℝ)) s)| with hF
    refine tvc_of_bounded h0.le h1
      (K := ∑ s ∈ Finset.range (T + 1), F s + |U.du c₀ * (1 - c₀)|) fun t => ?_
    have hK0 : 0 ≤ ∑ s ∈ Finset.range (T + 1), F s :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hab := abs_nonneg (U.du c₀ * (1 - c₀))
    rcases le_or_gt t T with h | h
    · have := Finset.single_le_sum (f := F) (fun s _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega : t < T + 1))
      exact le_trans this (by linarith)
    · rw [hcg t h, hag t h]; unfold per2; split_ifs
      · have e : U.du (1 - c₀) * (0 - (fun _ => (0 : ℝ)) t) = 0 := by simp
        rw [e, abs_zero]; linarith
      · have e : 1 - c₀ - (fun _ => (0 : ℝ)) t = 1 - c₀ := by simp
        rw [e]; linarith
  have hsum' : Summable (disc U β (gluedC U β c₀ x T)) := by
    have hp := (hasSum_disc_per2 U h0.le h1 (1 - c₀) c₀).summable
    have hd : Summable (fun t => disc U β (gluedC U β c₀ x T) t -
        disc U β (per2 (1 - c₀) c₀) t) := by
      apply summable_of_ne_finset_zero (s := Finset.range (T + 1))
      intro t ht
      rw [Finset.mem_range, not_lt] at ht
      simp only [disc, hcg t (by omega), sub_self]
    refine (hp.add hd).congr fun t => ?_
    ring
  exact hh_optimal_of_euler U h0.le ⟨hpos, hann, hb0.le, fun t => (hstep t).le⟩ hb0 hstep heu
    hcs htvc hsum'

/-- At the horizon the run-down holdings are exhausted. -/
theorem gluedA_horizon {c₀ W x : ℝ} {K : ℕ} (hsum : runSum U β K x = W + K) :
    gluedA U β c₀ W x (2 * K) (2 * K) = 0 := by
  unfold gluedA
  simp only [le_refl, ↓reduceIte]
  rw [sum_ye_even]
  unfold runSum at hsum
  rw [hsum]
  ring

/-- LS, pp. 1198-1199, case `u'(vS) < βu'(c₀)`: an equilibrium plan for the even agents exists.
It runs silver down over an even horizon `T = 2K ≥ 2` with strictly decreasing consumption and
`u'(c_{t-1}) = βu'(c_t)` (28.10.2), exhausts the silver at `T`, satisfies `u'(c_T) ≥ βu'(c₀)`,
and continues with `(c₀, 1 - c₀, ...)` from the odd date `T + 1`. The horizon is the smallest
even date at which the Euler inequality holds. -/
theorem commodity_case2 (h0 : 0 < β) (h1 : β < 1) {c₀ W : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    (hc : U.du c₀ = β * U.du (1 - c₀)) (hW : 0 < W) (hcase : U.du W < β * U.du c₀) :
    ∃ (K : ℕ) (x : ℝ), 1 ≤ K ∧ 0 < x ∧
      Optimal U β ye (fun _ => 1) (fun _ => 0) W (gluedC U β c₀ x (2 * K))
        (gluedA U β c₀ W x (2 * K)) ∧
      (∀ t < 2 * K, gluedC U β c₀ x (2 * K) (t + 1) < gluedC U β c₀ x (2 * K) t ∧
        U.du (gluedC U β c₀ x (2 * K) t) = β * U.du (gluedC U β c₀ x (2 * K) (t + 1))) ∧
      gluedA U β c₀ W x (2 * K) (2 * K) = 0 ∧
      β * U.du c₀ ≤ U.du (gluedC U β c₀ x (2 * K) (2 * K)) := by
  classical
  choose xs hxs0 hxs using fun k => runSum_root U h0 h1 hW k
  have hu := U.du_pos c₀ hc0
  have hex : ∃ k, β * U.du c₀ ≤ U.du (U.chi β (2 * k) (xs k)) := by
    obtain ⟨cs, hcs0, -, hcsd⟩ := U.exists_du_eq hW hcase.le
    have hhalf := U.root_gt_half h1 hc0 hc1 hc
    have hcs : c₀ < cs := by
      by_contra h
      have := U.du_le hcs0 (not_lt.1 h)
      nlinarith
    obtain ⟨k, hk⟩ := exists_nat_ge ((W - cs) / (2 * cs - 1))
    refine ⟨k, ?_⟩
    have hb : W + k ≤ cs * (2 * k + 1) := by
      rw [div_le_iff₀ (by linarith)] at hk; nlinarith
    have hmin : ((2 * k + 1 : ℕ) : ℝ) * U.chi β (2 * k) (xs k) ≤ runSum U β k (xs k) := by
      unfold runSum
      have := Finset.card_nsmul_le_sum (Finset.range (2 * k + 1)) (fun t => U.chi β t (xs k))
        (U.chi β (2 * k) (xs k)) (fun t ht => U.chi_anti h0 h1 (hxs0 k)
          (by rw [Finset.mem_range] at ht; omega))
      rwa [Finset.card_range, nsmul_eq_mul] at this
    rw [hxs k] at hmin
    push_cast at hmin
    have hle : U.chi β (2 * k) (xs k) ≤ cs := by
      by_contra h
      have : cs * (2 * k + 1) < U.chi β (2 * k) (xs k) * (2 * k + 1) :=
        mul_lt_mul_of_pos_right (not_le.1 h) (by positivity)
      nlinarith
    rw [← hcsd]
    exact U.du_le (U.chi_spec h0 h1.le (hxs0 k) _).1 hle
  set K := Nat.find hex with hKdef
  have hKspec : β * U.du c₀ ≤ U.du (U.chi β (2 * K) (xs K)) := Nat.find_spec hex
  have hK1 : 1 ≤ K := by
    by_contra h
    have hK0 : K = 0 := by omega
    rw [hK0] at hKspec
    have e0 : runSum U β 0 (xs 0) = xs 0 := by
      simp [runSum, U.chi_zero (hxs0 0)]
    have : xs 0 = W := by rw [← e0, hxs 0]; simp
    rw [mul_zero, U.chi_zero (hxs0 0), this] at hKspec
    linarith
  set j := K - 1 with hj
  have hKj : K = j + 1 := by omega
  have hmin : ¬ β * U.du c₀ ≤ U.du (U.chi β (2 * j) (xs j)) := Nat.find_min hex (by omega)
  have hx := hxs0 K
  have hend : 1 - c₀ ≤ U.chi β (2 * K) (xs K) := by
    have hspK := U.chi_spec h0 h1.le hx (2 * K)
    rcases le_or_gt (xs j) (xs K) with hxx | hxx
    · have hspj := U.chi_spec h0 h1.le (hxs0 j) (2 * j)
      have hb2 : 0 < β ^ (2 * j) := pow_pos h0 _
      have e1 : β ^ (2 * K) = β ^ (2 * j) * β ^ 2 := by rw [hKj, ← pow_add]; ring_nf
      have a1 : U.du (U.chi β (2 * K) (xs K)) ≤ U.du (xs j) / β ^ (2 * K) := by
        rw [hspK.2.2]
        exact div_le_div_of_nonneg_right (U.du_le (hxs0 j) hxx) (pow_pos h0 _).le
      have a2 : U.du (xs j) / β ^ (2 * K) < U.du (1 - c₀) := by
        rw [e1, ← div_div, ← hspj.2.2, div_lt_iff₀ (by positivity)]
        have := not_le.1 hmin
        nlinarith
      by_contra h
      have := U.du_lt (hspK.1) (not_le.1 h)
      linarith
    · have hlt : ∑ t ∈ Finset.range (2 * j + 1), U.chi β t (xs K) <
          runSum U β j (xs j) :=
        Finset.sum_lt_sum_of_nonempty Finset.nonempty_range_add_one
          fun t _ => U.chi_lt h0 h1.le hx hxx t
      have hsplit := runSum_succ U (β := β) j (xs K)
      rw [← hKj, hxs K] at hsplit
      rw [hxs j] at hlt
      unfold runSum at hsplit
      have hs : 1 < U.chi β (2 * j + 1) (xs K) + U.chi β (2 * j + 2) (xs K) := by
        have hKr : (K : ℝ) = j + 1 := by rw [hKj]; push_cast; ring
        linarith
      have e := U.chi_euler h0 h1.le hx (2 * j + 1)
      have hz := (U.chi_spec h0 h1.le hx (2 * j + 2)).1
      have := pair_gt U hc0 hc h0 hz e.symm hs
      have e2 : 2 * j + 2 = 2 * K := by omega
      rw [e2] at this
      exact this.le
  refine ⟨K, xs K, hK1, hx, glued_optimal U h0 h1 hc0 hc1 hc hx hK1 (hxs K) hend hKspec,
    fun t ht => ?_, gluedA_horizon U (hxs K), ?_⟩
  · unfold gluedC
    simp only [show t + 1 ≤ 2 * K by omega, show t ≤ 2 * K by omega, ↓reduceIte]
    exact ⟨U.chi_succ_lt h0 h1 hx t, (U.chi_euler h0 h1.le hx t).symm⟩
  · unfold gluedC
    simp only [le_refl, ↓reduceIte]
    exact hKspec

/-- LS, §28.10.1, p. 1198: for every initial silver wealth `W = vS > 0` the even agents have an
optimal plan (case 1 or case 2). -/
theorem even_optimal_exists (h0 : 0 < β) (h1 : β < 1) {c₀ W : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    (hc : U.du c₀ = β * U.du (1 - c₀)) (hW : 0 < W) :
    ∃ c a, Optimal U β ye (fun _ => 1) (fun _ => 0) W c a := by
  rcases le_or_gt (β * U.du c₀) (U.du W) with h | h
  · exact ⟨_, _, commodity_case1 U h0 h1 hc0 hc1 hc hW h⟩
  · obtain ⟨K, x, -, -, ho, -⟩ := commodity_case2 U h0 h1 hc0 hc1 hc hW h
    exact ⟨_, _, ho⟩

/-- LS, Definition 6, p. 1197: a competitive equilibrium of the commodity-money economy exists
for every `S > 0` and `v > 0`, with the odd agents' allocation `(c₀, 1 - c₀, ...)`. -/
theorem definition_6_exists (h0 : 0 < β) (h1 : β < 1) {c₀ v S : ℝ} (hc0 : 0 < c₀)
    (hc1 : c₀ < 1) (hc : U.du c₀ = β * U.du (1 - c₀)) (hv : 0 < v) (hS : 0 < S) :
    ∃ ce ae, Definition6 U β (v * S) (per2 c₀ (1 - c₀)) ce (per2 (1 - c₀) 0) ae := by
  obtain ⟨ce, ae, he⟩ := even_optimal_exists U h0 h1 hc0 hc1 hc (mul_pos hv hS)
  exact ⟨ce, ae, commodity_odd_optimal U h0 h1 hc0 hc1 hc, he⟩

/-- LS, §28.10.2, p. 1199 (virtue of fiat money): endowing the even agents also with fiat money
worth `1 - c₀` at the price level `p = M/(N(1 - c₀))` raises their time-0 wealth from `W` to
`W + (1 - c₀)` (fiat money and silver both return one), and every optimal plan at the higher
wealth is strictly better than every optimal plan at `W`; the odd agents' allocation is
unchanged, so the fiat equilibrium Pareto-dominates the commodity-money equilibrium. -/
theorem fiat_virtue {c₀ W : ℝ} (hc1 : c₀ < 1) {c a c' a' : ℕ → ℝ}
    (ho : Optimal U β ye (fun _ => 1) (fun _ => 0) W c a)
    (ho' : Optimal U β ye (fun _ => 1) (fun _ => 0) (W + (1 - c₀)) c' a') :
    ∑' t, disc U β c t < ∑' t, disc U β c' t := by
  set c'' := Function.update c 0 (c 0 + (1 - c₀)) with hc''
  have hf := ho.1
  have hpos : ∀ t, 0 < c'' t := fun t => by
    rcases t with _ | t
    · rw [hc'', Function.update_self]; linarith [hf.1 0]
    · rw [hc'', Function.update_of_ne (by omega)]; exact hf.1 _
  have hf'' : Feasible ye (fun _ => 1) (fun _ => 0) (W + (1 - c₀)) c'' a :=
    ⟨hpos, hf.2.1, by rw [hc'', Function.update_self]; linarith [hf.2.2.1], fun t => by
      rw [hc'', Function.update_of_ne (by omega)]; exact hf.2.2.2 t⟩
  have hsum := ho.2.1.hasSum.update 0 (β ^ 0 * U.u (c 0 + (1 - c₀)))
  have hdisc : Function.update (disc U β c) 0 (β ^ 0 * U.u (c 0 + (1 - c₀))) = disc U β c'' := by
    funext t
    rcases t with _ | t
    · simp [disc, hc'']
    · rw [Function.update_of_ne (by omega)]
      simp only [disc, hc'', Function.update_of_ne (by omega : t + 1 ≠ 0)]
  rw [hdisc] at hsum
  have hle := ho'.2.2 c'' a hf'' hsum.summable
  rw [hsum.tsum_eq] at hle
  have hinc := U.u_lt (hf.1 0) (by linarith : c 0 < c 0 + (1 - c₀))
  have hd0 : disc U β c 0 = U.u (c 0) := by simp [disc]
  rw [hd0, pow_zero, one_mul] at hle
  linarith

/-- LS, p. 1198: in case `u'(vS) ≥ βu'(c₀)` net exports of silver at `t = 0` are `S - (1 - c₀)/v`:
the country starts with `S` and ends the period with the odd agent's holding `m^o_0`, worth
`vm^o_0 = 1 - c₀`, while the even agent holds none. -/
theorem commodity_case1_exports {S v c₀ mo me : ℝ} (hv : 0 < v) (hmo : v * mo = 1 - c₀)
    (hme : v * me = 0) : S - (mo + me) = S - (1 - c₀) / v := by
  have hv' := hv.ne'
  have h1 : mo = (1 - c₀) / v := by field_simp; linarith
  have h2 : me = 0 := by
    rcases mul_eq_zero.1 hme with h | h
    · exact absurd h hv'
    · exact h
  rw [h1, h2, add_zero]

end LS.CreditCurrency
