/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCreditCurrency.MonetaryEconomy

/-!
# The Friedman rule

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §28.6, pp. 1182-1185.

The currency stock follows `M_t = (1 + τ)M_{t-1}` through lump-sum transfers `τM_{t-1}/(2N)` to
every household. Write `MN = M_{-1}/N`.

* `eq_28_6_1`: the quantity-theory guess `M_t/p_t = k` gives `p_t = (1 + τ)p_{t-1}`.
* `eq_28_6_2_exists`: (28.6.2) `u'(c₀) = (β/(1 + τ))u'(1 - c₀)` has a unique root;
  `friedman_p0`: `(1 - c₀)p₀ = (M_{-1}/N)(1 + τ/2)`.
* `eq_28_6_3_iff`: given (28.6.2), the even agent's condition (28.6.3) holds iff
  `(u'(c₀)/u'(1 - c₀))² ≤ 1` iff `c₀ ≥ .5` iff `1 + τ ≥ β`.
* `friedman_equilibrium`: for every `1 + τ ≥ β` the periodic allocation with `p_t = (1+τ)^tp₀`
  is a competitive equilibrium; `friedman_necessary`: conversely an equilibrium of this form
  with odd agents holding money forces (28.6.2) and `1 + τ ≥ β` (this is Exercise 28.5).
* Welfare (§28.6.1): the closed forms of `U^o(c₀)`, `U^e(c₀)` (`welfare_hasSum_odd`,
  `welfare_hasSum_even`), their derivatives and strict concavity (`welfare_deriv_odd`,
  `welfare_deriv_even`, `welfare_strictConcave_odd`, `welfare_strictConcave_even`); the odd
  agents' optimum is (28.6.4), the zero-inflation equilibrium (`welfare_odd_max`); the even
  agents' unconstrained optimum lies below `.5` and on `[.5, 1)` they prefer the smallest `c₀`
  (`welfare_even_max_lt_half`, `welfare_even_decreasing`); both types prefer zero inflation to any
  positive inflation (`prefer_zero_inflation`); `Ū = (u(c₀) + u(1 - c₀))/(2(1 - β))` is
  maximised uniquely at `c₀ = .5` (`welfare_veil`, `welfare_veil_max`), which is the Friedman rule
  `1 + τ = β` (`friedman_rule`).
* Figure 28.6.1: every stationary monetary allocation other than Friedman's rule is
  Pareto-dominated (`fig_28_6_1_inside`) and Friedman's rule is Pareto optimal
  (`fig_28_6_1_friedman_optimal`).
-/

open Filter Topology

namespace LS.CreditCurrency

variable (U : Utility) {β : ℝ}

/-- LS, (28.6.1), p. 1182: if `M_t = (1 + τ)M_{t-1}` and `M_t/p_t = k ≠ 0` for all `t`, then
`p_t = (1 + τ)p_{t-1}`. -/
theorem eq_28_6_1 {τ k : ℝ} {M p : ℕ → ℝ} (hk : k ≠ 0) (hp : ∀ t, 0 < p t)
    (hM : ∀ t, M (t + 1) = (1 + τ) * M t) (hq : ∀ t, M t / p t = k) (t : ℕ) :
    p (t + 1) = (1 + τ) * p t := by
  have h1 := hq (t + 1)
  have h2 := hq t
  have a := (hp t).ne'
  have b := (hp (t + 1)).ne'
  rw [div_eq_iff b] at h1
  rw [div_eq_iff a] at h2
  rw [hM t, h2] at h1
  have : k * ((1 + τ) * p t - p (t + 1)) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hk
  · linarith

/-- LS, (28.6.2), p. 1182: for `1 + τ > 0` the equation `1/(1 + τ) - u'(c₀)/(βu'(1 - c₀)) = 0`,
i.e. `u'(c₀) = (β/(1 + τ))u'(1 - c₀)`, has a unique root in `(0, 1)`. -/
theorem eq_28_6_2_exists (h0 : 0 < β) {τ : ℝ} (hτ : 0 < 1 + τ) :
    ∃ c₀, (0 < c₀ ∧ c₀ < 1 ∧ U.du c₀ = β / (1 + τ) * U.du (1 - c₀)) ∧
      ∀ c, 0 < c → c < 1 → U.du c = β / (1 + τ) * U.du (1 - c) → c = c₀ := by
  obtain ⟨c₀, hc0, hc1, hc⟩ := U.exists_root (κ := β / (1 + τ)) (div_pos h0 hτ) one_pos
  exact ⟨c₀, ⟨hc0, hc1, hc⟩, fun c h1 h2 h => U.root_unique (div_pos h0 hτ) h1 h2 hc0 hc1 h hc⟩

/-- LS, p. 1182: the odd agent's time-0 budget `p₀c₀ + M₀/N = p₀ + τM_{-1}/(2N)` with
`M₀ = (1 + τ)M_{-1}` gives `(1 - c₀)p₀ = (M_{-1}/N)(1 + τ/2)`. -/
theorem friedman_p0 {τ p₀ c₀ MN : ℝ} (h : p₀ * c₀ + (1 + τ) * MN = p₀ * 1 + τ * MN / 2) :
    (1 - c₀) * p₀ = MN * (1 + τ / 2) := by linarith

/-- LS, (28.6.3), p. 1183: given (28.6.2), the even agent's condition
`1/(1 + τ) ≤ u'(1 - c₀)/(βu'(c₀))` holds iff `(u'(c₀)/u'(1 - c₀))² ≤ 1`, iff `c₀ ≥ .5`, iff
`1 + τ ≥ β`. -/
theorem eq_28_6_3_iff (h0 : 0 < β) {τ c₀ : ℝ} (hτ : 0 < 1 + τ) (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    (hc : U.du c₀ = β / (1 + τ) * U.du (1 - c₀)) :
    (1 / (1 + τ) ≤ U.du (1 - c₀) / (β * U.du c₀) ↔ (U.du c₀ / U.du (1 - c₀)) ^ 2 ≤ 1) ∧
      ((U.du c₀ / U.du (1 - c₀)) ^ 2 ≤ 1 ↔ 1 / 2 ≤ c₀) ∧ (1 / 2 ≤ c₀ ↔ β ≤ 1 + τ) := by
  have ha : 0 < U.du c₀ := U.du_pos _ hc0
  have hb : 0 < U.du (1 - c₀) := U.du_pos _ (by linarith)
  have hab : U.du c₀ / U.du (1 - c₀) = β / (1 + τ) := by rw [hc]; field_simp
  have hL : 1 / (1 + τ) ≤ U.du (1 - c₀) / (β * U.du c₀) ↔ β ≤ 1 + τ := by
    rw [div_le_div_iff₀ hτ (by positivity), hc]
    have e : 1 * (β * (β / (1 + τ) * U.du (1 - c₀))) =
        (β ^ 2 / (1 + τ) ^ 2) * (U.du (1 - c₀) * (1 + τ)) := by field_simp
    rw [e, mul_le_iff_le_one_left (by positivity), div_le_one (by positivity),
      sq_le_sq₀ h0.le hτ.le]
  have hR : (U.du c₀ / U.du (1 - c₀)) ^ 2 ≤ 1 ↔ β ≤ 1 + τ := by
    rw [hab, div_pow, div_le_one (by positivity), sq_le_sq₀ h0.le hτ.le]
  have hH : 1 / 2 ≤ c₀ ↔ β ≤ 1 + τ := by
    constructor
    · intro h
      by_contra h'
      have hk : 1 < β / (1 + τ) := by rw [lt_div_iff₀ hτ]; linarith
      have := U.root_lt_half hk hc1 hc
      linarith
    · intro h
      rcases h.lt_or_eq with h | h
      · have hk : β / (1 + τ) < 1 := by rw [div_lt_one hτ]; exact h
        linarith [U.root_gt_half hk hc0 hc1 hc]
      · have : U.du c₀ = 1 * U.du (1 - c₀) := by rw [hc, h, div_self hτ.ne']
        linarith [U.root_eq_half hc0 hc1 this]
  exact ⟨hL.trans hR.symm, hR.trans hH.symm, hH⟩

/-- The nominal transfer to each household at `t`: `τM_{t-1}/(2N) = τ(1 + τ)^t MN/2`. -/
noncomputable def friedmanTransfer (τ MN : ℝ) (t : ℕ) : ℝ := τ * (1 + τ) ^ t * MN / 2

/-- A competitive equilibrium with money growth `1 + τ` and lump-sum transfers (LS, §28.6,
p. 1182; Definition 3 with the government budget `M_t = (1 + τ)M_{t-1}`). -/
def FriedmanEqm (U : Utility) (β τ MN : ℝ) (p co ce mo me : ℕ → ℝ) (moi mei : ℝ) : Prop :=
  (∀ t, 0 < p t) ∧ NominalOptimal U β p yo (friedmanTransfer τ MN) 1 moi co mo ∧
    NominalOptimal U β p ye (friedmanTransfer τ MN) 1 mei ce me ∧ (∀ t, co t + ce t = 1) ∧
    (∀ t, mo t + me t = (1 + τ) ^ (t + 1) * MN) ∧ moi + mei = MN

/-- LS, (28.6.1)-(28.6.3), pp. 1182-1183: for any `τ` with `1 + τ ≥ β`, the periodic allocation
(28.4.3) with `c₀` the root of (28.6.2), `p_t = (1 + τ)^tp₀`, `(1 - c₀)p₀ = MN(1 + τ/2)` and all
money held by whoever has just received goods is a competitive equilibrium. -/
theorem friedman_equilibrium (h0 : 0 < β) (h1 : β < 1) {τ c₀ MN : ℝ} (hτ : β ≤ 1 + τ)
    (hc0 : 0 < c₀) (hc1 : c₀ < 1) (hc : U.du c₀ = β / (1 + τ) * U.du (1 - c₀)) (hMN : 0 < MN) :
    FriedmanEqm U β τ MN (fun t => (1 + τ) ^ t * (MN * (1 + τ / 2) / (1 - c₀)))
      (per2 c₀ (1 - c₀)) (per2 (1 - c₀) c₀)
      (fun t => per2 1 0 t * ((1 + τ) ^ (t + 1) * MN))
      (fun t => per2 0 1 t * ((1 + τ) ^ (t + 1) * MN)) 0 MN := by
  have hτ0 : 0 < 1 + τ := by linarith
  have hc1' : 0 < 1 - c₀ := by linarith
  have hh : 0 < 1 + τ / 2 := by linarith
  set p₀ := MN * (1 + τ / 2) / (1 - c₀) with hp₀
  have hp0 : 0 < p₀ := by positivity
  have hp : ∀ t, 0 < (1 + τ) ^ t * p₀ := fun t => by positivity
  set k := (1 + τ) * MN / p₀ with hk
  set s := τ * MN / (2 * p₀) with hs
  have h2τ : (2 : ℝ) + τ ≠ 0 := by linarith
  have hks : k - s = 1 - c₀ := by
    rw [hk, hs, hp₀]; field_simp; ring
  have hks2 : s + k / (1 + τ) = 1 - c₀ := by
    rw [← hks, hk, hs]; field_simp; ring
  have hinc : ∀ (Y0 Y1 : ℝ), (fun t => per2 Y0 Y1 t + friedmanTransfer τ MN t /
      ((1 + τ) ^ t * p₀)) = per2 (Y0 + s) (Y1 + s) := by
    intro Y0 Y1; funext t
    have : friedmanTransfer τ MN t / ((1 + τ) ^ t * p₀) = s := by
      unfold friedmanTransfer; rw [hs]; have := (pow_pos hτ0 t).ne'; field_simp
    rw [this]; unfold per2; split_ifs <;> rfl
  have hret : (fun t : ℕ => (1 : ℝ) * ((1 + τ) ^ t * p₀) / ((1 + τ) ^ (t + 1) * p₀)) =
      fun _ => 1 / (1 + τ) := by
    funext t; rw [pow_succ]; have := (pow_pos hτ0 t).ne'; field_simp
  have hhold : ∀ (A B : ℝ), (fun t => per2 A B t * ((1 + τ) ^ (t + 1) * MN) /
      ((1 + τ) ^ t * p₀)) = per2 (A * k) (B * k) := by
    intro A B; funext t; rw [hk, pow_succ]; have := (pow_pos hτ0 t).ne'
    unfold per2; split_ifs <;> field_simp
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos (1 - c₀) hc1'
  have half := ((eq_28_6_3_iff U h0 hτ0 hc0 hc1 hc).2.2).2 hτ
  have hle : U.du c₀ ≤ U.du (1 - c₀) := U.du_le (by linarith) (by linarith)
  have e0 : β * (1 / (1 + τ)) * U.du (1 - c₀) = U.du c₀ := by rw [hc]; ring
  have e1 : β * (1 / (1 + τ)) * U.du c₀ ≤ U.du (1 - c₀) := by
    have : β / (1 + τ) ≤ 1 := by rw [div_le_one hτ0]; exact hτ
    have h2 : β * (1 / (1 + τ)) * U.du c₀ ≤ U.du c₀ := by
      rw [← div_eq_mul_one_div]; nlinarith
    linarith
  have hkpos : 0 < k := by positivity
  have hks3 : s + 1 / (1 + τ) * k = 1 - c₀ := by rw [← hks2]; ring
  refine ⟨hp, ?_, ?_, fun t => ?_, fun t => ?_, by ring⟩
  · unfold yo
    rw [nominalOptimal_iff U hp, hinc, hret, hhold]
    simp only [one_mul, zero_mul, mul_zero, zero_div]
    exact per2_optimal U h0.le h1 hc0 hc1' hkpos.le le_rfl (by linarith) (by linarith)
      (by linarith [hks3]) e0.le (fun _ => e0) e1 (fun h => absurd h (lt_irrefl 0))
  · unfold ye
    rw [nominalOptimal_iff U hp, hinc, hret, hhold]
    simp only [one_mul, zero_mul, pow_zero]
    exact per2_optimal U h0.le h1 hc1' hc0 le_rfl hkpos.le
      (by rw [← hks2, hk]; field_simp; ring) (by linarith) (by linarith [hks3]) e1
      (fun h => absurd h (lt_irrefl 0)) e0.le (fun _ => e0)
  · unfold per2; split_ifs <;> ring
  · dsimp only; unfold per2; split_ifs <;> ring

/-- LS, (28.6.2)-(28.6.3), p. 1183, and Exercise 28.5, p. 1202 (necessity): in any equilibrium
of the form (28.4.3) with `p_t = (1 + τ)^tp₀` in which odd agents hold money at `t = 0`, `c₀`
solves (28.6.2), `c₀ ≥ .5`, and `1 + τ ≥ β`. -/
theorem friedman_necessary (h0 : 0 < β) {τ c₀ MN p₀ : ℝ} (hτ : 0 < 1 + τ)
    {mo me : ℕ → ℝ}
    (hE : FriedmanEqm U β τ MN (fun t => (1 + τ) ^ t * p₀) (per2 c₀ (1 - c₀))
      (per2 (1 - c₀) c₀) mo me 0 MN) (hmo : 0 < mo 0) :
    U.du c₀ = β / (1 + τ) * U.du (1 - c₀) ∧ 1 / 2 ≤ c₀ ∧ β ≤ 1 + τ := by
  obtain ⟨hp, ho, he, -⟩ := hE
  have hp0 : 0 < p₀ := by simpa using hp 0
  have ho' := (nominalOptimal_iff U hp).1 ho
  have he' := (nominalOptimal_iff U hp).1 he
  have hc0 : 0 < c₀ := by simpa using ho.1.1 0
  have hc1 : 0 < 1 - c₀ := by simpa using he.1.1 0
  have hR : (1 : ℝ) * ((1 + τ) ^ 0 * p₀) / ((1 + τ) ^ (0 + 1) * p₀) = 1 / (1 + τ) := by
    rw [zero_add, pow_one, pow_zero]; field_simp
  have eo := hh_euler_eq_of_optimal U h0 ho' 0 (by simpa using div_pos hmo hp0)
  have ee := hh_euler_le_of_optimal U h0 he' 0
  simp only [hR, per2_zero, per2_succ] at eo ee
  have hroot : U.du c₀ = β / (1 + τ) * U.du (1 - c₀) := by rw [← eo]; ring
  have h3 : 1 / (1 + τ) ≤ U.du (1 - c₀) / (β * U.du c₀) := by
    have := U.du_pos c₀ hc0
    rw [div_le_div_iff₀ hτ (by positivity)]
    have e2 := mul_le_mul_of_nonneg_right ee hτ.le
    have e3 : β * (1 / (1 + τ)) * U.du c₀ * (1 + τ) = β * U.du c₀ := by field_simp
    linarith
  have hiff := eq_28_6_3_iff U h0 hτ hc0 (by linarith) hroot
  have half := hiff.2.1.1 (hiff.1.1 h3)
  exact ⟨hroot, half, hiff.2.2.1 half⟩

/-- LS, §28.6.1, p. 1183: the odd agents' utility over allocations (28.4.3) is
`U^o(c₀) = (u(c₀) + βu(1 - c₀))/(1 - β²)`. -/
theorem welfare_hasSum_odd (h0 : 0 ≤ β) (h1 : β < 1) (c₀ : ℝ) :
    HasSum (disc U β (per2 c₀ (1 - c₀))) ((U.u c₀ + β * U.u (1 - c₀)) / (1 - β ^ 2)) :=
  hasSum_disc_per2 U h0 h1 _ _

/-- LS, §28.6.1, p. 1183: `U^e(c₀) = (u(1 - c₀) + βu(c₀))/(1 - β²)`. -/
theorem welfare_hasSum_even (h0 : 0 ≤ β) (h1 : β < 1) (c₀ : ℝ) :
    HasSum (disc U β (per2 (1 - c₀) c₀)) ((U.u (1 - c₀) + β * U.u c₀) / (1 - β ^ 2)) :=
  hasSum_disc_per2 U h0 h1 _ _

/-- LS, §28.6.1, p. 1183: `U^o′(c₀) = (u'(c₀) - βu'(1 - c₀))/(1 - β²)`. -/
theorem welfare_deriv_odd {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    HasDerivAt (fun x => (U.u x + β * U.u (1 - x)) / (1 - β ^ 2))
      ((U.du c - β * U.du (1 - c)) / (1 - β ^ 2)) c := by
  have h1 := U.hasDeriv c hc0
  have h2 := (U.hasDeriv (1 - c) (by linarith)).comp c ((hasDerivAt_id c).const_sub 1)
  have := (h1.add (h2.const_mul β)).div_const (1 - β ^ 2)
  convert this using 1
  · funext x; simp only [Function.comp_def, Pi.add_apply]
  · ring

/-- LS, §28.6.1, p. 1183: `U^e′(c₀) = (-u'(1 - c₀) + βu'(c₀))/(1 - β²)`. -/
theorem welfare_deriv_even {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    HasDerivAt (fun x => (U.u (1 - x) + β * U.u x) / (1 - β ^ 2))
      ((-U.du (1 - c) + β * U.du c) / (1 - β ^ 2)) c := by
  have h1 := U.hasDeriv c hc0
  have h2 := (U.hasDeriv (1 - c) (by linarith)).comp c ((hasDerivAt_id c).const_sub 1)
  have := (h2.add (h1.const_mul β)).div_const (1 - β ^ 2)
  convert this using 1
  · funext x; simp only [Function.comp_def, Pi.add_apply]
  · ring

/-- LS, §28.6.1, p. 1183: `U^o` is strictly concave on `(0, 1)`. -/
theorem welfare_strictConcave_odd (h0 : 0 ≤ β) (h1 : β < 1) :
    StrictConcaveOn ℝ (Set.Ioo 0 1) (fun x => (U.u x + β * U.u (1 - x)) / (1 - β ^ 2)) := by
  have hb : 0 < 1 - β ^ 2 := by nlinarith
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioo 0 1)
    (fun x hx => (welfare_deriv_odd U hx.1 hx.2).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioo]
  intro x hx y hy hxy
  rw [(welfare_deriv_odd U hx.1 hx.2).deriv, (welfare_deriv_odd U hy.1 hy.2).deriv]
  have a1 := U.du_lt hx.1 hxy
  have a2 := U.du_le (by linarith [hy.2] : (0 : ℝ) < 1 - y) (by linarith : 1 - y ≤ 1 - x)
  rw [div_lt_div_iff_of_pos_right hb]
  nlinarith

/-- LS, §28.6.1, p. 1183: `U^e` is strictly concave on `(0, 1)`. -/
theorem welfare_strictConcave_even (h0 : 0 ≤ β) (h1 : β < 1) :
    StrictConcaveOn ℝ (Set.Ioo 0 1) (fun x => (U.u (1 - x) + β * U.u x) / (1 - β ^ 2)) := by
  have hb : 0 < 1 - β ^ 2 := by nlinarith
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioo 0 1)
    (fun x hx => (welfare_deriv_even U hx.1 hx.2).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioo]
  intro x hx y hy hxy
  rw [(welfare_deriv_even U hx.1 hx.2).deriv, (welfare_deriv_even U hy.1 hy.2).deriv]
  have a1 := U.du_le hx.1 hxy.le
  have a2 := U.du_lt (by linarith [hy.2] : (0 : ℝ) < 1 - y) (by linarith : 1 - y < 1 - x)
  rw [div_lt_div_iff_of_pos_right hb]
  nlinarith

/-- LS, (28.6.4), pp. 1183-1184: the odd agents' preferred `c₀` is the root of
`u'(c₀)/(βu'(1 - c₀)) = 1`, the zero-inflation equilibrium: every other `c ∈ (0,1)` gives
strictly lower `U^o`. -/
theorem welfare_odd_max (h0 : 0 ≤ β) (h1 : β < 1) {cs c : ℝ} (hs0 : 0 < cs) (hs1 : cs < 1)
    (hs : U.du cs = β * U.du (1 - cs)) (hc0 : 0 < c) (hc1 : c < 1) (hne : c ≠ cs) :
    (U.u c + β * U.u (1 - c)) / (1 - β ^ 2) < (U.u cs + β * U.u (1 - cs)) / (1 - β ^ 2) := by
  have hb : 0 < 1 - β ^ 2 := by nlinarith
  rw [div_lt_div_iff_of_pos_right hb]
  have t1 := U.tangent_strict hs0 hc0 (Ne.symm hne)
  have t2 := U.tangent (by linarith : (0 : ℝ) < 1 - cs) (by linarith : (0 : ℝ) < 1 - c)
  have t3 := mul_le_mul_of_nonneg_left t2 h0
  have e : β * (U.du (1 - cs) * (1 - c - (1 - cs))) = U.du cs * (cs - c) := by rw [hs]; ring
  have e2 : β * (U.u (1 - cs) + U.du (1 - cs) * (1 - c - (1 - cs))) =
      β * U.u (1 - cs) + U.du cs * (cs - c) := by rw [mul_add, e]
  linarith

/-- LS, p. 1184: the even agents' preferred allocation, `U^e′(c₀) = 0`, has `c₀ < .5`. -/
theorem welfare_even_max_lt_half (h1 : β < 1) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hd : -U.du (1 - c) + β * U.du c = 0) : c < 1 / 2 := by
  have e : U.du (1 - c) = β * U.du (1 - (1 - c)) := by rw [sub_sub_cancel]; linarith
  have := U.root_gt_half h1 (by linarith) (by linarith) e
  linarith

/-- LS, p. 1184: on `[.5, 1)` the even agents' utility is strictly decreasing, so their
preferred stationary monetary equilibrium is the one with the smallest permissible `c₀ = .5`. -/
theorem welfare_even_decreasing (h0 : 0 < β) (h1 : β < 1) {c c' : ℝ} (hc : 1 / 2 ≤ c)
    (hcc : c < c') (hc1 : c' < 1) :
    (U.u (1 - c') + β * U.u c') / (1 - β ^ 2) < (U.u (1 - c) + β * U.u c) / (1 - β ^ 2) := by
  have hb : 0 < 1 - β ^ 2 := by nlinarith
  rw [div_lt_div_iff_of_pos_right hb]
  have t1 := U.tangent (by linarith : (0 : ℝ) < 1 - c) (by linarith : (0 : ℝ) < 1 - c')
  have t2 := U.tangent (by linarith : (0 : ℝ) < c) (by linarith : (0 : ℝ) < c')
  have hle : U.du c ≤ U.du (1 - c) := U.du_le (by linarith) (by linarith)
  have hu := U.du_pos c (by linarith)
  have key : (c' - c) * (β * U.du c - U.du (1 - c)) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by nlinarith)
  nlinarith

/-- LS, p. 1184: "all agents, both odd and even, ... prefer no inflation to positive inflation":
if `c₀(0)` and `c₀(τ)` are the roots of (28.6.2) at `τ = 0` and at some `τ > 0`, then both
`U^o` and `U^e` are strictly higher at `c₀(0)`. -/
theorem prefer_zero_inflation (h0 : 0 < β) (h1 : β < 1) {τ cz ct : ℝ} (hτ : 0 < τ)
    (hz0 : 0 < cz) (hz1 : cz < 1) (hz : U.du cz = β / (1 + 0) * U.du (1 - cz))
    (ht0 : 0 < ct) (ht1 : ct < 1) (ht : U.du ct = β / (1 + τ) * U.du (1 - ct)) :
    cz < ct ∧ (U.u ct + β * U.u (1 - ct)) / (1 - β ^ 2) <
        (U.u cz + β * U.u (1 - cz)) / (1 - β ^ 2) ∧
      (U.u (1 - ct) + β * U.u ct) / (1 - β ^ 2) <
        (U.u (1 - cz) + β * U.u cz) / (1 - β ^ 2) := by
  have hlt : β / (1 + τ) < β / (1 + 0) := by
    apply div_lt_div_of_pos_left h0 (by norm_num) (by linarith)
  have hczt : cz < ct := U.root_anti (div_pos h0 (by linarith)) hlt ht0 ht1 hz1 ht hz
  have hz' : U.du cz = β * U.du (1 - cz) := by rw [hz]; ring
  have hhalf : 1 / 2 < cz := U.root_gt_half (κ := β) h1 hz0 hz1 hz'
  exact ⟨hczt, welfare_odd_max U h0.le h1 hz0 hz1 hz' ht0 ht1 (ne_of_gt hczt),
    welfare_even_decreasing U h0 h1 hhalf.le hczt ht1⟩

/-- LS, p. 1184: under the veil of ignorance `Ū(c₀) = U^o(c₀)/2 + U^e(c₀)/2
= (u(c₀) + u(1 - c₀))/(2(1 - β))`. -/
theorem welfare_veil (h0 : 0 ≤ β) (h1 : β < 1) (c : ℝ) :
    (1 / 2) * ((U.u c + β * U.u (1 - c)) / (1 - β ^ 2)) +
        (1 / 2) * ((U.u (1 - c) + β * U.u c) / (1 - β ^ 2)) =
      (U.u c + U.u (1 - c)) / (2 * (1 - β)) := by
  have hb : (1 : ℝ) - β ≠ 0 := by linarith
  have hb' : (1 : ℝ) + β ≠ 0 := by linarith
  have h2 : (1 : ℝ) - β ^ 2 = (1 - β) * (1 + β) := by ring
  rw [h2]
  field_simp
  ring

/-- LS, p. 1184: the ex ante preferred allocation `Ū′(c₀) = 0` is `c₀ = .5`: every other
`c ∈ (0, 1)` gives strictly lower `Ū`. -/
theorem welfare_veil_max (h1 : β < 1) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hne : c ≠ 1 / 2) :
    (U.u c + U.u (1 - c)) / (2 * (1 - β)) < (U.u (1 / 2) + U.u (1 - 1 / 2)) / (2 * (1 - β)) := by
  have hb : 0 < 2 * (1 - β) := by linarith
  rw [div_lt_div_iff_of_pos_right hb]
  have t1 := U.tangent_strict (by norm_num : (0 : ℝ) < 1 / 2) hc0 (Ne.symm hne)
  have t2 := U.tangent (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : (0 : ℝ) < 1 - c)
  norm_num at t1 t2 ⊢
  linarith

/-- LS, p. 1184: the ex ante optimum `c₀ = .5` is supported iff `1 + τ = β`, and then
`p_t/p_{t+1} = 1/(1 + τ) = u'(c^o_t)/(βu'(c^o_{t+1})) = u'(c^e_t)/(βu'(c^e_{t+1})) = 1/β`:
the real return on money equals the common marginal rate of substitution and the net nominal
interest rate is zero (Friedman's rule). -/
theorem friedman_rule (h0 : 0 < β) {τ : ℝ} (hτ : 0 < 1 + τ) :
    (U.du (1 / 2) = β / (1 + τ) * U.du (1 - 1 / 2) ↔ 1 + τ = β) ∧
      (1 + τ = β → 1 / (1 + τ) = U.du (1 / 2) / (β * U.du (1 / 2)) ∧
        U.du (1 / 2) / (β * U.du (1 / 2)) = 1 / β ∧ β⁻¹ * (1 + τ) = 1) := by
  have hu := U.du_pos (1 / 2) (by norm_num)
  have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [e]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ⟨?_, ?_, ?_⟩⟩
  · have h2 : (β / (1 + τ) - 1) * U.du (1 / 2) = 0 := by rw [sub_mul, ← h]; ring
    rcases mul_eq_zero.1 h2 with h3 | h3
    · have : β / (1 + τ) = 1 := by linarith
      rw [div_eq_one_iff_eq hτ.ne'] at this
      exact this.symm
    · exact absurd h3 hu.ne'
  · rw [h, div_self h0.ne', one_mul]
  · rw [h]; field_simp
  · field_simp
  · rw [h]; field_simp

/-- LS, Figure 28.6.1, p. 1185: except for Friedman's rule (`c₀ = .5`), every stationary monetary
allocation lies inside the utility possibility frontier: a constant allocation makes both types
strictly better off. -/
theorem fig_28_6_1_inside (h0 : 0 < β) (h1 : β < 1) {c₀ : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    (hne : c₀ ≠ 1 / 2) :
    (U.u c₀ + β * U.u (1 - c₀)) / (1 - β ^ 2) <
        U.u ((c₀ + β * (1 - c₀)) / (1 + β)) / (1 - β) ∧
      (U.u (1 - c₀) + β * U.u c₀) / (1 - β ^ 2) <
        U.u (1 - (c₀ + β * (1 - c₀)) / (1 + β)) / (1 - β) := by
  have hne' : c₀ ≠ 1 - c₀ := by intro h; exact hne (by linarith)
  have e : 1 - (c₀ + β * (1 - c₀)) / (1 + β) = ((1 - c₀) + β * c₀) / (1 + β) := by
    have : (1 : ℝ) + β ≠ 0 := by linarith
    field_simp; ring
  refine ⟨periodic_dominated U h0 h1 hc0 (by linarith) hne', ?_⟩
  rw [e]
  exact periodic_dominated U h0 h1 (by linarith) hc0 (Ne.symm hne')

/-- LS, Figure 28.6.1, p. 1185: Friedman's rule allocation `c^o = c^e = .5` is Pareto optimal (it
is the Pareto optimum with weight `θ = .5`). -/
theorem fig_28_6_1_friedman_optimal (h0 : 0 ≤ β) (h1 : β < 1) {co ce : ℕ → ℝ}
    (hf : ParetoFeasible co ce) (hso : Summable (disc U β co)) (hse : Summable (disc U β ce))
    (ho : U.u (1 / 2) / (1 - β) ≤ ∑' t, disc U β co t)
    (he : U.u (1 - 1 / 2) / (1 - β) ≤ ∑' t, disc U β ce t) :
    ∑' t, disc U β co t = U.u (1 / 2) / (1 - β) ∧
      ∑' t, disc U β ce t = U.u (1 - 1 / 2) / (1 - β) :=
  pareto_optimal_const U h0 h1 (θ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hf hso hse ho he

end LS.CreditCurrency
