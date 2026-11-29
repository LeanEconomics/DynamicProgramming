/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCredibleGovernmentII.Competitive
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The Ramsey problem in recursive form

LS, §§25.3.1–25.3.2, 25.5 (items 2–3) and 25.6, pp. 1064–1065, 1070, 1072–1073.

The value of a sequence is `V(s) = ∑ β^t [u(f(x_t)) + v(m_t)]` (`Economy.V`) and the indirect
value `w(θ) = J(θ) = sup_{Γ(θ)} V` (`Economy.W`). Throughout, `0 ≤ β < 1` and `Regular`.

Proved:
* the value recursion and bounds (`ram_V_rec`, `ram_V_cons`, `ram_V_bound`), continuity of `V`
  on `E^ℕ` (`ram_V_continuousOn`) and attainment of `w(θ)` on the compact `Γ(θ)`
  (`ram_W_attained`): LS's `max` over infinite sequences exists;
* the **Bellman equation** (25.6.1)–(25.6.5) (`eq_25_6_1`) and its form (25.3.3)–(25.3.4) for the
  continuation Ramsey planner (`eq_25_3_3`); policy functions (25.3.5) (`eq_25_3_5`);
* recursive competitive equilibria (25.5.1) (`eq_25_5_1`): iterating `(h, m, x, Ψ)` on a set `T`
  gives a competitive equilibrium, and `T ⊆ Ω`;
* the Ramsey problem: its value `H` is attained (`ram_ramsey_attained`), (25.3.6)–(25.3.7)
  (`eq_25_3_6`) and (25.3.8)–(25.3.9) (`eq_25_3_8`) give it, and iterating the policy functions
  from the Ramsey planner's `(m₀, h₀, x₀, θ₁)` gives a Ramsey plan with a recursive
  representation (`ram_plan_iterate`; Chang's Proposition 3, LS footnote 5);
* the discounted telescoping lemmas used for values and one-shot deviations
  (`ram_telescope_le`, `ram_telescope_eq`).

Departure: (25.3.8) maximizes `J(θ)` over `θ = u′(f(x))(m + x)` without requiring `θ ∈ Ω`;
`J` is only defined on `Ω`, and `eq_25_3_8` adds `θ ∈ Ω`.
-/

namespace LS.CredibleGovernmentII

namespace Economy

variable (e : Economy)

/-- The value `∑_t β^t [u(f(x_t)) + v(m_t)]` of a sequence (LS (25.2.1) with `c_t = f(x_t)`). -/
noncomputable def V (s : ℕ → ℝ × ℝ × ℝ) : ℝ := ∑' t, e.β ^ t * e.ret (s t)

/-- The indirect value `w(θ) = J(θ) = sup {V(s) | s ∈ Γ(θ)}` (LS, pp. 1064, 1073). -/
noncomputable def W (θ : ℝ) : ℝ := sSup (e.V '' e.Gamma θ)

end Economy

variable {e : Economy}

/-- The period return is bounded on `E` (given `Regular`). -/
theorem ram_ret_bound (hreg : e.Regular) : ∃ M, ∀ a ∈ e.ESet, |e.ret a| ≤ M := by
  obtain ⟨C, hC⟩ := ce_ESet_isCompact.exists_bound_of_continuousOn (ce_ret_continuousOn hreg)
  exact ⟨C, fun a ha => by simpa [Real.norm_eq_abs] using hC a ha⟩

/-- A geometric bound gives summability of `β^t r_t`. -/
theorem ram_summable {β M : ℝ} {r : ℕ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hr : ∀ n, |r n| ≤ M) :
    Summable fun n => β ^ n * r n := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ0 hβ1).mul_left M) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hβ0, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hr n) (pow_nonneg hβ0 n)

/-- One-shot deviation / telescoping (inequality form). If `r_n + β w_{n+1} ≤ w_n` for all `n`
with `r`, `w` bounded and `0 ≤ β < 1`, then `∑ β^n r_n ≤ w_0`. -/
theorem ram_telescope_le {β M C : ℝ} {r w : ℕ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hr : ∀ n, |r n| ≤ M) (hw : ∀ n, |w n| ≤ C) (h : ∀ n, r n + β * w (n + 1) ≤ w n) :
    ∑' n, β ^ n * r n ≤ w 0 := by
  have hpart : ∀ N, (∑ n ∈ Finset.range N, β ^ n * r n) + β ^ N * w N ≤ w 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h1 := mul_le_mul_of_nonneg_left (h N) (pow_nonneg hβ0 N)
      have h2 : β ^ (N + 1) * w (N + 1) = β ^ N * (β * w (N + 1)) := by ring
      nlinarith
  have hsum := (ram_summable hβ0 hβ1 hr).hasSum.tendsto_sum_nat
  have hzero : Filter.Tendsto (fun N => β ^ N * w N) Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun N => β ^ N * C) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const C
    refine squeeze_zero_norm (fun N => ?_) ht
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hβ0]
    exact mul_le_mul_of_nonneg_left (hw N) (pow_nonneg hβ0 N)
  have := hsum.add hzero
  rw [add_zero] at this
  exact le_of_tendsto' this hpart

/-- Telescoping (equality form): `w_n = r_n + β w_{n+1}` with `r`, `w` bounded and `0 ≤ β < 1`
gives `∑ β^n r_n = w_0`. -/
theorem ram_telescope_eq {β M C : ℝ} {r w : ℕ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hr : ∀ n, |r n| ≤ M) (hw : ∀ n, |w n| ≤ C) (h : ∀ n, w n = r n + β * w (n + 1)) :
    ∑' n, β ^ n * r n = w 0 := by
  have h1 := ram_telescope_le hβ0 hβ1 hr hw fun n => (h n).symm.le
  have h2 := ram_telescope_le (r := fun n => -r n) (w := fun n => -w n) hβ0 hβ1
    (fun n => by rw [abs_neg]; exact hr n) (fun n => by rw [abs_neg]; exact hw n)
    fun n => by have := h n; linarith
  have h3 : ∑' n, β ^ n * -r n = -∑' n, β ^ n * r n := by
    rw [← tsum_neg]; congr 1; funext n; ring
  rw [h3] at h2
  linarith

/-- Summability of the value of a sequence in `E`. -/
theorem ram_V_summable {M : ℝ} (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1)
    (hM : ∀ a ∈ e.ESet, |e.ret a| ≤ M) {s : ℕ → ℝ × ℝ × ℝ} (hs : ∀ t, s t ∈ e.ESet) :
    Summable fun t => e.β ^ t * e.ret (s t) :=
  ram_summable hβ0 hβ1 fun t => hM _ (hs t)

/-- The value recursion `V(s) = u(f(x₀)) + v(m₀) + β V(s_{·+1})`. -/
theorem ram_V_rec {M : ℝ} (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1)
    (hM : ∀ a ∈ e.ESet, |e.ret a| ≤ M) {s : ℕ → ℝ × ℝ × ℝ} (hs : ∀ t, s t ∈ e.ESet) :
    e.V s = e.ret (s 0) + e.β * e.V (fun t => s (t + 1)) := by
  unfold Economy.V
  rw [(ram_V_summable hβ0 hβ1 hM hs).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, one_mul, pow_succ]
  congr 1
  congr 1
  funext t
  ring

/-- The value of `a` prepended to `s` is `u(f(x)) + v(m) + β V(s)`. -/
theorem ram_V_cons {M : ℝ} (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1)
    (hM : ∀ a ∈ e.ESet, |e.ret a| ≤ M) {a : ℝ × ℝ × ℝ} (ha : a ∈ e.ESet)
    {s : ℕ → ℝ × ℝ × ℝ} (hs : ∀ t, s t ∈ e.ESet) :
    e.V (ccons a s) = e.ret a + e.β * e.V s := by
  have hcs : ∀ t, ccons a s t ∈ e.ESet := fun t => by cases t with
    | zero => exact ha
    | succ n => exact hs n
  rw [ram_V_rec hβ0 hβ1 hM hcs]
  rfl

/-- Values of sequences in `E` are bounded by `M / (1 − β)`. -/
theorem ram_V_bound {M : ℝ} (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1)
    (hM : ∀ a ∈ e.ESet, |e.ret a| ≤ M) {s : ℕ → ℝ × ℝ × ℝ} (hs : ∀ t, s t ∈ e.ESet) :
    |e.V s| ≤ M / (1 - e.β) := by
  have hsum := ram_V_summable hβ0 hβ1 hM hs
  have hg := (summable_geometric_of_lt_one hβ0 hβ1).mul_left M
  have hle : ∀ t, |e.β ^ t * e.ret (s t)| ≤ M * e.β ^ t := fun t => by
    rw [abs_mul, abs_pow, abs_of_nonneg hβ0, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM _ (hs t)) (pow_nonneg hβ0 t)
  have h1 : |e.V s| ≤ ∑' t, M * e.β ^ t := by
    unfold Economy.V
    rw [abs_le]
    constructor
    · have := Summable.tsum_le_tsum (f := fun t => -(M * e.β ^ t))
        (g := fun t => e.β ^ t * e.ret (s t)) (fun t => by
          have := hle t; rw [abs_le] at this; linarith) hg.neg hsum
      rw [tsum_neg] at this; linarith
    · exact Summable.tsum_le_tsum (fun t => (le_abs_self _).trans (hle t)) hsum hg
  rw [tsum_mul_left, tsum_geometric_of_lt_one hβ0 hβ1] at h1
  rwa [div_eq_mul_inv]

/-- `V` is continuous on `E^ℕ` in the product topology (uniform convergence of the discounted
partial sums). -/
theorem ram_V_continuousOn (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) :
    ContinuousOn e.V (Set.univ.pi fun _ => e.ESet) := by
  obtain ⟨M, hM⟩ := ram_ret_bound hreg
  refine continuousOn_tsum (u := fun n => M * e.β ^ n) (fun n => ?_)
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_left M) fun n s hs => ?_
  · exact continuousOn_const.mul ((ce_ret_continuousOn hreg).comp
      (continuous_apply n).continuousOn fun s hs => hs n (Set.mem_univ n))
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hβ0, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM _ (hs n (Set.mem_univ n))) (pow_nonneg hβ0 n)

/-- LS, p. 1073 (step 1, the `max`): for `θ ∈ Ω` the supremum `w(θ)` over `Γ(θ)` is attained. -/
theorem ram_W_attained (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) {θ : ℝ}
    (hθ : θ ∈ e.Omega) :
    ∃ s ∈ e.Gamma θ, IsGreatest (e.V '' e.Gamma θ) (e.V s) ∧ e.W θ = e.V s := by
  obtain ⟨s, hs, hmax⟩ := (ce_gamma_isCompact hreg θ).exists_isMaxOn
    ((ce_gamma_nonempty_iff θ).2 hθ)
    ((ram_V_continuousOn hreg hβ0 hβ1).mono fun s hs => ce_subset_pi hs.1)
  have hG : IsGreatest (e.V '' e.Gamma θ) (e.V s) :=
    ⟨⟨s, hs, rfl⟩, by rintro _ ⟨s', hs', rfl⟩; exact hmax hs'⟩
  exact ⟨s, hs, hG, hG.csSup_eq⟩

/-- `V(s) ≤ w(θ)` for `s ∈ Γ(θ)`. -/
theorem ram_V_le_W (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) {θ : ℝ}
    {s : ℕ → ℝ × ℝ × ℝ} (hs : s ∈ e.Gamma θ) : e.V s ≤ e.W θ := by
  obtain ⟨s', -, hG, hW⟩ := ram_W_attained hreg hβ0 hβ1 ⟨s, hs.1, hs.2⟩
  rw [hW]
  exact hG.2 ⟨s, hs, rfl⟩

/-- `|w(θ)| ≤ M / (1 − β)` on `Ω`. -/
theorem ram_W_bound (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) {M : ℝ}
    (hM : ∀ a ∈ e.ESet, |e.ret a| ≤ M) {θ : ℝ} (hθ : θ ∈ e.Omega) :
    |e.W θ| ≤ M / (1 - e.β) := by
  obtain ⟨s, hs, -, hW⟩ := ram_W_attained hreg hβ0 hβ1 hθ
  rw [hW]
  exact ram_V_bound hβ0 hβ1 hM fun t => (hs.1 t).1

/-- **Proposition: the Bellman equation** (25.6.1)–(25.6.5) (LS, p. 1073). For `θ ∈ Ω`,
`w(θ) = max {u(f(x)) + v(m) + β w(θ′)}` over `(m, h, x) ∈ E`, `θ′ ∈ Ω`, `θ = u′(f(x))(m + x)`,
`−x = m(1 − h)` and the Euler condition; the maximum is attained. -/
theorem eq_25_6_1 (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) {θ : ℝ}
    (hθ : θ ∈ e.Omega) :
    IsGreatest {y | ∃ a θ', θ' ∈ e.Omega ∧ e.Feas a θ' ∧ e.theta a = θ ∧
      y = e.ret a + e.β * e.W θ'} (e.W θ) := by
  obtain ⟨M, hM⟩ := ram_ret_bound hreg
  -- every candidate value is the value of a competitive equilibrium in `Γ(θ)`
  have hup : ∀ a θ', θ' ∈ e.Omega → e.Feas a θ' → e.theta a = θ →
      e.ret a + e.β * e.W θ' ≤ e.W θ := by
    intro a θ' hθ' hF hth
    obtain ⟨s', hs', -, hW'⟩ := ram_W_attained hreg hβ0 hβ1 hθ'
    have hcons : ccons a s' ∈ e.Gamma θ := ⟨ce_cons (by rw [hs'.2]; exact hF) hs'.1, hth⟩
    have := ram_V_le_W hreg hβ0 hβ1 hcons
    rwa [ram_V_cons hβ0 hβ1 hM hF.1 fun t => (hs'.1 t).1, ← hW'] at this
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs, -, hW⟩ := ram_W_attained hreg hβ0 hβ1 hθ
    have hθ1 : e.theta (s 1) ∈ e.Omega := ⟨_, ce_shift hs.1 1, rfl⟩
    have hF : e.Feas (s 0) (e.theta (s 1)) := ce_iff.1 hs.1 0
    refine ⟨s 0, e.theta (s 1), hθ1, hF, hs.2, le_antisymm ?_ (hup _ _ hθ1 hF hs.2)⟩
    rw [hW, ram_V_rec hβ0 hβ1 hM fun t => (hs.1 t).1]
    have : e.V (fun t => s (t + 1)) ≤ e.W (e.theta (s 1)) :=
      ram_V_le_W hreg hβ0 hβ1 ⟨ce_shift hs.1 1, rfl⟩
    nlinarith
  · rintro _ ⟨a, θ', hθ', hF, hth, rfl⟩
    exact hup a θ' hθ' hF hth

/-- LS, (25.3.4a)–(25.3.4e), p. 1064: given (25.3.4b) `θ = u′(f(x))(m + x)`, the constraints of
the continuation Ramsey problem are those of (25.6.2)–(25.6.5). -/
theorem eq_25_3_4 (a : ℝ × ℝ × ℝ) (θ θ' : ℝ) :
    ((θ ≤ e.up (e.f a.2.2) * a.2.2 + e.vp a.1 * a.1 + e.β * θ' ∧
      (a.1 < e.mbar → θ = e.up (e.f a.2.2) * a.2.2 + e.vp a.1 * a.1 + e.β * θ')) ∧
      θ = e.up (e.f a.2.2) * (a.1 + a.2.2) ∧ Budget a ∧ a ∈ e.ESet) ↔
      (e.Feas a θ' ∧ e.theta a = θ) := by
  constructor
  · rintro ⟨h1, h2, hb, hE⟩
    have hth : e.theta a = θ := h2.symm
    refine ⟨⟨hE, hb, ?_⟩, hth⟩
    rw [eq_25_3_2_euler, hth]
    exact h1
  · rintro ⟨⟨hE, hb, heu⟩, hth⟩
    rw [eq_25_3_2_euler, hth] at heu
    exact ⟨heu, hth.symm, hb, hE⟩

/-- LS, (25.3.3)–(25.3.4), p. 1064: the continuation Ramsey planner's Bellman equation
`J(θ) = max {u(f(x)) + v(m) + β J(θ′)}` subject to (25.3.4a)–(25.3.4e), with `J = w`. -/
theorem eq_25_3_3 (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) {θ : ℝ}
    (hθ : θ ∈ e.Omega) :
    IsGreatest {y | ∃ a θ', (θ ≤ e.up (e.f a.2.2) * a.2.2 + e.vp a.1 * a.1 + e.β * θ' ∧
      (a.1 < e.mbar → θ = e.up (e.f a.2.2) * a.2.2 + e.vp a.1 * a.1 + e.β * θ')) ∧
      θ = e.up (e.f a.2.2) * (a.1 + a.2.2) ∧ Budget a ∧ a ∈ e.ESet ∧ θ' ∈ e.Omega ∧
      y = e.u (e.f a.2.2) + e.v a.1 + e.β * e.W θ'} (e.W θ) := by
  convert eq_25_6_1 hreg hβ0 hβ1 hθ using 1
  ext y
  constructor
  · rintro ⟨a, θ', h1, h2, hb, hE, hθ', rfl⟩
    obtain ⟨hF, hth⟩ := (eq_25_3_4 a θ θ').1 ⟨h1, h2, hb, hE⟩
    exact ⟨a, θ', hθ', hF, hth, rfl⟩
  · rintro ⟨a, θ', hθ', hF, hth, rfl⟩
    obtain ⟨h1, h2, hb, hE⟩ := (eq_25_3_4 a θ θ').2 ⟨hF, hth⟩
    exact ⟨a, θ', h1, h2, hb, hE, hθ', rfl⟩

/-- LS, (25.3.5), p. 1064: policy functions `(m, h, x)(θ)` and `θ′ = g(θ)` attaining the Bellman
equation on `Ω`. -/
theorem eq_25_3_5 (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) :
    ∃ (pol : ℝ → ℝ × ℝ × ℝ) (g : ℝ → ℝ), ∀ θ ∈ e.Omega, g θ ∈ e.Omega ∧
      e.Feas (pol θ) (g θ) ∧ e.theta (pol θ) = θ ∧
      e.W θ = e.ret (pol θ) + e.β * e.W (g θ) := by
  have h : ∀ θ ∈ e.Omega, ∃ a θ', θ' ∈ e.Omega ∧ e.Feas a θ' ∧ e.theta a = θ ∧
      e.W θ = e.ret a + e.β * e.W θ' := fun θ hθ => (eq_25_6_1 hreg hβ0 hβ1 hθ).1
  choose! pol g hg using h
  exact ⟨pol, g, hg⟩

/-- LS, (25.5.1), p. 1070: a **competitive equilibrium with a recursive representation**. If
`(h, m, x)(θ) = pol θ` and `Ψ` satisfy, for every `θ` in a set `T`, `Ψ(θ) ∈ T`, feasibility with
continuation `Ψ(θ)` and `θ(pol θ) = θ`, then a first-period `a₀` with continuation `θ₁ ∈ T`,
followed by iteration of `(pol, Ψ)` from `θ₁`, is a competitive equilibrium; and `T ⊆ Ω`
(LS: "the range and domain of `Ψ` are both `Ω`"). -/
theorem eq_25_5_1 {T : Set ℝ} {pol : ℝ → ℝ × ℝ × ℝ} {Ψ : ℝ → ℝ}
    (hT : ∀ θ ∈ T, Ψ θ ∈ T ∧ e.Feas (pol θ) (Ψ θ) ∧ e.theta (pol θ) = θ)
    {a0 : ℝ × ℝ × ℝ} {θ1 : ℝ} (hθ1 : θ1 ∈ T) (ha0 : e.Feas a0 θ1) :
    ccons a0 (fun n => pol (Ψ^[n] θ1)) ∈ e.CE ∧ T ⊆ e.Omega := by
  have hmaps : Set.MapsTo Ψ T T := fun θ hθ => (hT θ hθ).1
  refine ⟨ce_iff.2 fun t => ?_, fun θ hθ => ?_⟩
  · cases t with
    | zero =>
      change e.Feas a0 (e.theta (pol (Ψ^[0] θ1)))
      rw [Function.iterate_zero, id_eq, (hT θ1 hθ1).2.2]
      exact ha0
    | succ n =>
      change e.Feas (pol (Ψ^[n] θ1)) (e.theta (pol (Ψ^[n + 1] θ1)))
      rw [(hT _ (hmaps.iterate (n + 1) hθ1)).2.2, Function.iterate_succ_apply']
      exact (hT _ (hmaps.iterate n hθ1)).2.1
  · have hSG : T ⊆ e.B T := fun θ hθ =>
      ⟨pol θ, Ψ θ, (hT θ hθ).1, (hT θ hθ).2.1, (hT θ hθ).2.2.symm⟩
    exact ce_B_selfGeneration hSG (hSG hθ)

/-- The Ramsey problem (LS, p. 1072) has a solution: some competitive equilibrium maximizes `V`
over `CE` (for `π̲ ≤ 1 ≤ π̄`, `0 ≤ m̄`). -/
theorem ram_ramsey_attained (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1)
    (hlo : e.plo ≤ 1) (hhi : 1 ≤ e.phi) (hm : 0 ≤ e.mbar) :
    ∃ s ∈ e.CE, IsGreatest (e.V '' e.CE) (e.V s) := by
  obtain ⟨s, hs, hmax⟩ := (ce_isCompact hreg).exists_isMaxOn ⟨_, ce_nonempty hlo hhi hm⟩
    ((ram_V_continuousOn hreg hβ0 hβ1).mono ce_subset_pi)
  exact ⟨s, hs, ⟨s, hs, rfl⟩, by rintro _ ⟨s', hs', rfl⟩; exact hmax hs'⟩

/-- LS, (25.3.8)–(25.3.9), p. 1065, and step 2 on p. 1073: the Ramsey value `H` is
`max_{θ ∈ Ω} w(θ)`, equivalently the maximum of `J(θ)` over `θ = u′(f(x))(m + x)` with
`(m, h, x) ∈ E`, (25.3.7b) and `θ ∈ Ω`. -/
theorem eq_25_3_8 (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) {H : ℝ}
    (hH : IsGreatest (e.V '' e.CE) H) :
    IsGreatest (e.W '' e.Omega) H ∧
      IsGreatest {y | ∃ a, a ∈ e.ESet ∧ Budget a ∧ e.theta a ∈ e.Omega ∧ y = e.W (e.theta a)}
        H := by
  have h1 : IsGreatest (e.W '' e.Omega) H := by
    obtain ⟨⟨s, hs, rfl⟩, hub⟩ := hH
    refine ⟨⟨e.theta (s 0), ⟨s, hs, rfl⟩, le_antisymm ?_ (ram_V_le_W hreg hβ0 hβ1 ⟨hs, rfl⟩)⟩,
      ?_⟩
    · obtain ⟨s', hs', -, hW⟩ := ram_W_attained hreg hβ0 hβ1 ⟨s, hs, rfl⟩
      rw [hW]
      exact hub ⟨s', hs'.1, rfl⟩
    · rintro _ ⟨θ, hθ, rfl⟩
      obtain ⟨s', hs', -, hW⟩ := ram_W_attained hreg hβ0 hβ1 hθ
      rw [hW]
      exact hub ⟨s', hs'.1, rfl⟩
  refine ⟨h1, ?_, ?_⟩
  · obtain ⟨⟨θ, ⟨s, hs, rfl⟩, hθ⟩, -⟩ := h1
    exact ⟨s 0, (hs 0).1, (hs 0).2.1, ⟨s, hs, rfl⟩, hθ.symm⟩
  · rintro _ ⟨a, -, -, hθ, rfl⟩
    exact h1.2 ⟨_, hθ, rfl⟩

/-- LS, (25.3.6)–(25.3.7), p. 1065: the Ramsey value `H` is
`max {u(f(x)) + v(m) + β J(θ)}` over `(m, h, x) ∈ E`, `θ ∈ Ω`, (25.3.7a) and (25.3.7b), where
`θ` is the continuation handed to the time-1 planner. -/
theorem eq_25_3_6 (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) {H : ℝ}
    (hH : IsGreatest (e.V '' e.CE) H) :
    IsGreatest {y | ∃ a θ, θ ∈ e.Omega ∧ e.Feas a θ ∧ y = e.ret a + e.β * e.W θ} H := by
  obtain ⟨M, hM⟩ := ram_ret_bound hreg
  obtain ⟨⟨θ0, hθ0, hθ0H⟩, -⟩ := (eq_25_3_8 hreg hβ0 hβ1 hH).1
  obtain ⟨⟨a, θ', hθ', hF, -, hy⟩, -⟩ := eq_25_6_1 hreg hβ0 hβ1 hθ0
  refine ⟨⟨a, θ', hθ', hF, by rw [← hθ0H, hy]⟩, ?_⟩
  rintro _ ⟨a, θ, hθ, hF, rfl⟩
  have hmem : e.theta a ∈ e.Omega := ce_B_factorization.symm.subset ⟨a, θ, hθ, hF, rfl⟩
  exact ((eq_25_6_1 hreg hβ0 hβ1 hmem).2 ⟨a, θ, hθ, hF, rfl, rfl⟩).trans
    ((eq_25_3_8 hreg hβ0 hβ1 hH).1.2 ⟨_, hmem, rfl⟩)

/-- LS, p. 1065 and footnote 5 (Chang's Proposition 3): **a Ramsey plan with a recursive
representation**. Let `(a₀, θ₁)` attain (25.3.6) and let `(pol, g)` be policy functions (25.3.5).
Then `a₀` followed by iteration of the policies from `θ₁` is a competitive equilibrium whose
value is the Ramsey value `H`: it solves the Ramsey problem. -/
theorem ram_plan_iterate (hreg : e.Regular) (hβ0 : 0 ≤ e.β) (hβ1 : e.β < 1) {H : ℝ}
    (hH : IsGreatest (e.V '' e.CE) H) {pol : ℝ → ℝ × ℝ × ℝ} {g : ℝ → ℝ}
    (hpol : ∀ θ ∈ e.Omega, g θ ∈ e.Omega ∧ e.Feas (pol θ) (g θ) ∧ e.theta (pol θ) = θ ∧
      e.W θ = e.ret (pol θ) + e.β * e.W (g θ))
    {a0 : ℝ × ℝ × ℝ} {θ1 : ℝ} (hθ1 : θ1 ∈ e.Omega) (ha0 : e.Feas a0 θ1)
    (hval : H = e.ret a0 + e.β * e.W θ1) :
    ccons a0 (fun n => pol (g^[n] θ1)) ∈ e.CE ∧ e.V (ccons a0 fun n => pol (g^[n] θ1)) = H ∧
      IsGreatest (e.V '' e.CE) (e.V (ccons a0 fun n => pol (g^[n] θ1))) := by
  obtain ⟨M, hM⟩ := ram_ret_bound hreg
  have hT : ∀ θ ∈ e.Omega, g θ ∈ e.Omega ∧ e.Feas (pol θ) (g θ) ∧ e.theta (pol θ) = θ :=
    fun θ hθ => ⟨(hpol θ hθ).1, (hpol θ hθ).2.1, (hpol θ hθ).2.2.1⟩
  obtain ⟨hCE, -⟩ := eq_25_5_1 hT hθ1 ha0
  suffices hV : e.V (ccons a0 fun n => pol (g^[n] θ1)) = H from ⟨hCE, hV, hV ▸ hH⟩
  have hmaps : Set.MapsTo g e.Omega e.Omega := fun θ hθ => (hpol θ hθ).1
  have htail : e.V (fun n => pol (g^[n] θ1)) = e.W θ1 := by
    unfold Economy.V
    refine ram_telescope_eq (M := M) (C := M / (1 - e.β)) (w := fun n => e.W (g^[n] θ1)) hβ0
      hβ1 (fun n => hM _ (hpol _ (hmaps.iterate n hθ1)).2.1.1)
      (fun n => ram_W_bound hreg hβ0 hβ1 hM (hmaps.iterate n hθ1)) fun n => ?_
    simp only
    rw [Function.iterate_succ_apply']
    exact (hpol _ (hmaps.iterate n hθ1)).2.2.2
  rw [ram_V_cons hβ0 hβ1 hM ha0.1 fun n => (hpol _ (hmaps.iterate n hθ1)).2.1.1, htail, hval]

end LS.CredibleGovernmentII
