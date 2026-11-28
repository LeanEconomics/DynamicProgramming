/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCreditCurrency.FriedmanRule

/-!
# Inflationary finance and legal restrictions

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §28.7-28.8,
pp. 1185-1192.

The government prints money to buy `g = G/N` goods per period: `M_t - M_{t-1} = p_tG`.

* `eq_28_7_2`: real balances `m̃_t = M_t/(Np_t)` obey `m̃_t = R_{t-1}m̃_{t-1} + g`.
* `definition_4_equilibrium`: given `(c₀, R)` solving (28.7.4) and (28.7.5), the periodic
  allocation (28.7.3), `p_t = p₀R^{-t}` with `p₀ = M_{-1}/(N(1 - c₀ - g))` and `M_t/N = (1-c₀)p_t`
  is a competitive equilibrium (**Definition 4**); `eq_28_7_5`, `eq_28_7_6`, `inflation_p0`.
* `eq_28_7_7`: for power utility, (28.7.6) holds iff `m₀ = m̃(R) = x/(1 + x)` with
  `x = (βR^{1-δ})^{1/δ}`; `eq_28_7_8_of_root`: a root of (28.7.8) `m̃(R)(1 - R) = g` gives an
  equilibrium pair `(c₀, R)`.
* **Correction** (`money_demand_strictMono`, `money_demand_const`, `money_demand_strictAnti`,
  `money_demand_slope_misprint`): the demand for real balances is strictly increasing in `R` for
  `δ < 1`, constant for `δ = 1` and strictly decreasing for `δ > 1`, the reverse of the two slope
  statements on p. 1188. Figure 28.7.3 (labelled `δ = 2`) shows a curve rising from about `.1`;
  `fig_28_7_3_check` proves that at `R = .1` demand exceeds `.75` for `δ = 2` but is below `.1`
  for `δ = 1/2`.
* Revenue `m̃(R)(1 - R)`: for `δ ≥ 1` it is strictly decreasing, so (28.7.8) has at most one
  root (`revenue_unique`); for `δ > 1` there is exactly one root for every `g ∈ (0, 1)`
  (`revenue_exists_gt_one`), and for `δ = 1` the root is `R = 1 - g(1 + β)/β`
  (`revenue_root_log`). For `δ < 1` revenue vanishes as `R → 0` and at `R = 1` (a Laffer curve),
  so every `g` below the revenue at some `R̂` has two roots (`laffer_two_roots`).
* §28.8: the marginal rates of substitution are `R` and `1/(β²R) > 1` (`legal_mrs_odd`,
  `legal_mrs_even`); lowering `c₀` slightly while keeping the revenue `g` makes both types
  strictly better off (`legal_pareto_improvement`), and the new allocation is the minimum-saving
  scheme `F = 1 - c₀'` at the higher return `R' = (1 - c₀' - g)/(1 - c₀')`
  (`legal_scheme_return`). The budget line is `c₁ = R(1 - c₀)`; the printed `c₁ = (1 - R)c₀`
  does not pass through the endowment point `(1, 0)` (`legal_budget_line_misprint`).
-/

open Filter Topology

namespace LS.CreditCurrency

variable (U : Utility) {β : ℝ}

/-- LS, (28.7.2), p. 1186: dividing the government budget `M_t - M_{t-1} = p_tG` by `Np_t` gives
`m̃_t = R_{t-1}m̃_{t-1} + g` with `m̃_t = M_t/(Np_t)` and `R_{t-1} = p_{t-1}/p_t`. -/
theorem eq_28_7_2 {Mt Mt1 pt pt1 g : ℝ} (hp : 0 < pt) (hp1 : 0 < pt1)
    (h : Mt - Mt1 = pt * g) : Mt / pt = pt1 / pt * (Mt1 / pt1) + g := by
  field_simp
  linarith

/-- LS, Definition 4, p. 1186 (per `N`): price levels, money supplies `MN_t = M_t/N` with
`M_{-1}/N = MNi`, optimal plans, the government budget, and market clearing. -/
def Definition4 (U : Utility) (β g MNi : ℝ) (p MN co ce mo me : ℕ → ℝ) (moi mei : ℝ) : Prop :=
  (∀ t, 0 < p t) ∧ NominalOptimal U β p yo (fun _ => 0) 1 moi co mo ∧
    NominalOptimal U β p ye (fun _ => 0) 1 mei ce me ∧
    (MN 0 - MNi = p 0 * g ∧ ∀ t, MN (t + 1) - MN t = p (t + 1) * g) ∧
    (∀ t, co t + ce t + g = 1) ∧ (∀ t, mo t + me t = MN t) ∧ moi + mei = MNi

/-- LS, (28.7.5), p. 1186: `(1 - c₀)R = 1 - c₀ - g` iff `R = (1 - c₀ - g)/(1 - c₀)`. -/
theorem eq_28_7_5 {c₀ g R : ℝ} (hc : c₀ < 1) :
    (1 - c₀) * R = 1 - c₀ - g ↔ R = (1 - c₀ - g) / (1 - c₀) := by
  have : 1 - c₀ ≠ 0 := by linarith
  constructor <;> intro h
  · field_simp; linarith
  · rw [h]; field_simp

/-- LS, (28.7.6), p. 1187: with (28.7.5), (28.7.4) reads `βR = u'(1 - m₀)/u'(Rm₀)` where
`m₀ = 1 - c₀`. -/
theorem eq_28_7_6 {c₀ g R : ℝ} (hc : c₀ < 1) (h5 : R = (1 - c₀ - g) / (1 - c₀))
    (h4 : U.du c₀ = β * R * U.du (1 - c₀ - g)) (hpos : 0 < 1 - c₀ - g) :
    β * R = U.du (1 - (1 - c₀)) / U.du (R * (1 - c₀)) := by
  have hne : 1 - c₀ ≠ 0 := by linarith
  have e : R * (1 - c₀) = 1 - c₀ - g := by rw [h5]; field_simp
  rw [e, sub_sub_cancel, h4]
  have := (U.du_pos _ hpos).ne'
  field_simp

/-- LS, p. 1188: the time-0 government budget `m̃ - g = M_{-1}/(Np₀)` with `m̃ = 1 - c₀` gives
`p₀ = M_{-1}/(N(1 - c₀ - g))`. -/
theorem inflation_p0 {c₀ g MNi p₀ : ℝ} (hp : 0 < p₀) (hpos : 0 < 1 - c₀ - g)
    (h : (1 - c₀) - g = MNi / p₀) : p₀ = MNi / (1 - c₀ - g) := by
  field_simp
  rw [eq_div_iff hp.ne'] at h
  linarith

/-- LS, (28.7.3)-(28.7.5), pp. 1186-1188: if `0 < g`, `0 < c₀`, `c₀ + g < 1`,
`R = (1 - c₀ - g)/(1 - c₀)` and (28.7.4) `u'(c₀) = βRu'(1 - c₀ - g)`, then the periodic
allocation (28.7.3), the price levels `p_t = p₀/R^t` with `p₀ = M_{-1}/(N(1 - c₀ - g))`, the
money supply `M_t/N = (1 - c₀)p_t`, and money held by whoever has just received goods form a
competitive equilibrium (Definition 4). -/
theorem definition_4_equilibrium (h0 : 0 < β) (h1 : β < 1) {c₀ g R MNi : ℝ} (hg : 0 < g)
    (hc0 : 0 < c₀) (hcg : c₀ + g < 1) (h5 : R = (1 - c₀ - g) / (1 - c₀))
    (h4 : U.du c₀ = β * R * U.du (1 - c₀ - g)) (hMN : 0 < MNi) :
    Definition4 U β g MNi (fun t => MNi / (1 - c₀ - g) / R ^ t)
      (fun t => (1 - c₀) * (MNi / (1 - c₀ - g) / R ^ t)) (per2 c₀ (1 - c₀ - g))
      (per2 (1 - c₀ - g) c₀) (fun t => per2 1 0 t * ((1 - c₀) * (MNi / (1 - c₀ - g) / R ^ t)))
      (fun t => per2 0 1 t * ((1 - c₀) * (MNi / (1 - c₀ - g) / R ^ t))) 0 MNi := by
  have hc1 : 0 < 1 - c₀ := by linarith
  have hcg' : 0 < 1 - c₀ - g := by linarith
  have hR0 : 0 < R := by rw [h5]; positivity
  have hR1 : R < 1 := by rw [h5, div_lt_one hc1]; linarith
  have hRc : R * (1 - c₀) = 1 - c₀ - g := by rw [h5]; field_simp
  set p₀ := MNi / (1 - c₀ - g) with hp₀
  have hp0 : 0 < p₀ := by positivity
  have hp : ∀ t, 0 < p₀ / R ^ t := fun t => by positivity
  have hret : (fun t : ℕ => (1 : ℝ) * (p₀ / R ^ t) / (p₀ / R ^ (t + 1))) = fun _ => R := by
    funext t; rw [pow_succ]; have := (pow_pos hR0 t).ne'; field_simp
  have hhold : ∀ (A B : ℝ), (fun t => per2 A B t * ((1 - c₀) * (p₀ / R ^ t)) / (p₀ / R ^ t)) =
      per2 (A * (1 - c₀)) (B * (1 - c₀)) := by
    intro A B; funext t; have := (pow_pos hR0 t).ne'
    unfold per2; split_ifs <;> field_simp
  have hu := U.du_pos c₀ hc0
  have hu' := U.du_pos _ hcg'
  have hβR : β * R < 1 := by nlinarith
  have e0 : β * R * U.du (1 - c₀ - g) = U.du c₀ := h4.symm
  have e1 : β * R * U.du c₀ ≤ U.du (1 - c₀ - g) := by
    rw [h4]
    have : β * R * (β * R) < 1 := by nlinarith
    nlinarith
  refine ⟨hp, ?_, ?_, ⟨?_, fun t => ?_⟩, fun t => ?_, fun t => ?_, by ring⟩
  · rw [nominalOptimal_iff U hp, real_income_zero, hret, hhold]
    simp only [one_mul, zero_mul, zero_div]
    unfold yo
    exact per2_optimal U h0.le h1 hc0 hcg' hc1.le le_rfl (by ring) (by ring) (by linarith)
      e0.le (fun _ => e0) e1 (fun h => absurd h (lt_irrefl 0))
  · rw [nominalOptimal_iff U hp, real_income_zero, hret, hhold]
    simp only [one_mul, zero_mul, pow_zero, div_one]
    unfold ye
    exact per2_optimal U h0.le h1 hcg' hc0 le_rfl hc1.le
      (by rw [hp₀]; field_simp; ring) (by linarith) (by ring) e1
      (fun h => absurd h (lt_irrefl 0)) e0.le (fun _ => e0)
  · dsimp only; rw [pow_zero, div_one, hp₀]; field_simp; ring
  · have := (pow_pos hR0 t).ne'
    have : (1 - c₀) * (p₀ / R ^ (t + 1)) - (1 - c₀) * (p₀ / R ^ t) =
        p₀ / R ^ (t + 1) * ((1 - c₀) * (1 - R)) := by rw [pow_succ]; field_simp
    rw [this, show (1 - c₀) * (1 - R) = g by linarith]
  · unfold per2; split_ifs <;> ring
  · dsimp only; unfold per2; split_ifs <;> ring

/-- The demand for real balances (28.7.7): `m̃(R) = x/(1 + x)` with `x = (βR^{1-δ})^{1/δ}`. -/
noncomputable def mtilde (β δ R : ℝ) : ℝ :=
  (β * R ^ (1 - δ)) ^ δ⁻¹ / (1 + (β * R ^ (1 - δ)) ^ δ⁻¹)

/-- `x(R) = (βR^{1-δ})^{1/δ} = β^{1/δ}R^{(1-δ)/δ}`. -/
theorem mtilde_x_eq {δ R : ℝ} (hβ : 0 < β) (hR : 0 < R) :
    (β * R ^ (1 - δ)) ^ δ⁻¹ = β ^ δ⁻¹ * R ^ ((1 - δ) * δ⁻¹) := by
  rw [Real.mul_rpow hβ.le (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le]

/-- `x(R) = (βR)^{1/δ}/R`. -/
theorem mtilde_x_eq' {δ R : ℝ} (hβ : 0 < β) (hR : 0 < R) (hδ : δ ≠ 0) :
    (β * R ^ (1 - δ)) ^ δ⁻¹ = (β * R) ^ δ⁻¹ / R := by
  rw [mtilde_x_eq hβ hR, Real.mul_rpow hβ.le hR.le, mul_div_assoc]
  congr 1
  have : (1 - δ) * δ⁻¹ = δ⁻¹ - 1 := by field_simp
  rw [this, Real.rpow_sub_one hR.ne']

/-- LS, (28.7.7), p. 1187: with power utility `u'(c) = c^{-δ}`, the condition (28.7.6)
`βR = u'(1 - m₀)/u'(Rm₀)` holds iff `m₀ = m̃(R)`. -/
theorem eq_28_7_7 {δ R m : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hR : 0 < R) (hm0 : 0 < m)
    (hm1 : m < 1) : β * R = (1 - m) ^ (-δ) / (R * m) ^ (-δ) ↔ m = mtilde β δ R := by
  have h1m : 0 < 1 - m := by linarith
  set z := R * m / (1 - m) with hz
  have hz0 : 0 < z := by positivity
  have key : (1 - m) ^ (-δ) / (R * m) ^ (-δ) = z ^ δ := by
    rw [Real.rpow_neg h1m.le, Real.rpow_neg (by positivity), hz,
      Real.div_rpow (by positivity) h1m.le]
    have := (Real.rpow_pos_of_pos h1m δ).ne'
    have := (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < R * m) δ).ne'
    field_simp
  rw [key]
  unfold mtilde
  rw [mtilde_x_eq' hβ hR hδ.ne']
  have hX : 0 < (β * R) ^ δ⁻¹ / R := by positivity
  constructor
  · intro h
    have hz' : z = (β * R) ^ δ⁻¹ := by rw [h, Real.rpow_rpow_inv hz0.le hδ.ne']
    have hzR : z / R = m / (1 - m) := by rw [hz]; field_simp
    rw [← hz', hzR]
    field_simp
    ring
  · intro h
    have hmz : z = (β * R) ^ δ⁻¹ := by
      rw [hz, h]
      field_simp
      rw [add_sub_cancel_right, div_self hR.ne']
    rw [hmz, Real.rpow_inv_rpow (by positivity) hδ.ne']

/-- `x/(1 + x)` is strictly increasing on `[0, ∞)`. -/
theorem frac_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : a / (1 + a) < b / (1 + b) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Correction to p. 1188**: for `δ < 1` the demand for real balances is strictly increasing in
`R`. -/
theorem money_demand_strictMono {δ : ℝ} (hβ : 0 < β) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    StrictMonoOn (mtilde β δ) (Set.Ioi 0) := by
  intro R₁ h1 R₂ _ h12
  unfold mtilde
  have hR1 : 0 < R₁ := h1
  have a := Real.rpow_lt_rpow hR1.le h12 (by linarith : (0 : ℝ) < 1 - δ)
  have b : β * R₁ ^ (1 - δ) < β * R₂ ^ (1 - δ) := mul_lt_mul_of_pos_left a hβ
  have hp : 0 < R₁ ^ (1 - δ) := Real.rpow_pos_of_pos hR1 _
  have hpos : 0 < β * R₁ ^ (1 - δ) := mul_pos hβ hp
  have c := Real.rpow_lt_rpow hpos.le b (inv_pos.2 hδ0)
  exact frac_lt (Real.rpow_nonneg hpos.le _) c

/-- LS, p. 1188: for `δ = 1` the demand for real balances is the constant `β/(1 + β)`. -/
theorem money_demand_const (R : ℝ) : mtilde β 1 R = β / (1 + β) := by
  unfold mtilde
  simp

/-- **Correction to p. 1188**: for `δ > 1` the demand for real balances is strictly decreasing in
`R`. -/
theorem money_demand_strictAnti {δ : ℝ} (hβ : 0 < β) (hδ1 : 1 < δ) :
    StrictAntiOn (mtilde β δ) (Set.Ioi 0) := by
  intro R₁ h1 R₂ h2 h12
  unfold mtilde
  have a := Real.rpow_lt_rpow_of_neg (Set.mem_Ioi.1 h1) h12 (by linarith : 1 - δ < 0)
  have b : β * R₂ ^ (1 - δ) < β * R₁ ^ (1 - δ) := mul_lt_mul_of_pos_left a hβ
  have hpos : 0 < β * R₂ ^ (1 - δ) := by
    have := Real.rpow_pos_of_pos (Set.mem_Ioi.1 h2) (1 - δ); positivity
  have c := Real.rpow_lt_rpow hpos.le b (inv_pos.2 (by linarith : (0 : ℝ) < δ))
  exact frac_lt (Real.rpow_nonneg hpos.le _) c

/-- **Counterexample to the slope statements on p. 1188** ("for `δ ≥ 1`, the demand function
for currency slopes upward"; "the demand for real balances is downward sloping ... when
`δ < 1`"): at `δ = 2` demand falls from `R = 1/2` to `R = 1`, and at `δ = 1/2` it rises. -/
theorem money_demand_slope_misprint (hβ : 0 < β) :
    mtilde β 2 1 < mtilde β 2 (1 / 2) ∧ mtilde β (1 / 2) (1 / 2) < mtilde β (1 / 2) 1 :=
  ⟨money_demand_strictAnti hβ (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1) (by norm_num),
    money_demand_strictMono hβ (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1) (by norm_num)⟩

/-- **Figure 28.7.3** (p. 1189, labelled `β = .95`, `δ = 2`) plots demand rising from about `.1`
at `R = .1`. In fact at `R = .1` demand exceeds `.75` for `δ = 2` and is below `.1` for
`δ = 1/2`: the figure is drawn for `δ = 1/2`. -/
theorem fig_28_7_3_check :
    3 / 4 < mtilde (19 / 20) 2 (1 / 10) ∧ mtilde (19 / 20) (1 / 2) (1 / 10) < 1 / 10 := by
  constructor
  · unfold mtilde
    have e : (19 / 20 : ℝ) * (1 / 10) ^ ((1 : ℝ) - 2) = 19 / 2 := by
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; norm_num
    rw [e]
    have h3 : (3 : ℝ) < (19 / 2) ^ (2 : ℝ)⁻¹ := by
      rw [show (3 : ℝ) = (9) ^ (2 : ℝ)⁻¹ by
        rw [show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, Real.rpow_rpow_inv (by norm_num)
          (by norm_num)]]
      exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    rw [lt_div_iff₀ (by positivity)]
    linarith
  · unfold mtilde
    have e : ((19 / 20 : ℝ) * (1 / 10) ^ ((1 : ℝ) - 1 / 2)) ^ (1 / 2 : ℝ)⁻¹ =
        (19 / 20) ^ 2 * (1 / 10) := by
      rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, Real.rpow_two, mul_pow,
        ← Real.rpow_two ((1 / 10 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        show ((1 : ℝ) - 1 / 2) * 2 = 1 by norm_num, Real.rpow_one]
    rw [e]
    norm_num

/-- The revenue from the inflation tax, `m̃(R)(1 - R)` (LS, (28.7.8), p. 1187). -/
noncomputable def revenue (β δ R : ℝ) : ℝ := mtilde β δ R * (1 - R)

/-- `m̃(R) > 0`. -/
theorem mtilde_pos {δ R : ℝ} (hβ : 0 < β) (hR : 0 < R) : 0 < mtilde β δ R := by
  unfold mtilde
  have : 0 < β * R ^ (1 - δ) := by have := Real.rpow_pos_of_pos hR (1 - δ); positivity
  have := Real.rpow_pos_of_pos this δ⁻¹
  positivity

/-- `m̃(R) < 1`. -/
theorem mtilde_lt_one {δ R : ℝ} (hβ : 0 < β) (hR : 0 < R) : mtilde β δ R < 1 := by
  unfold mtilde
  have : 0 < β * R ^ (1 - δ) := by have := Real.rpow_pos_of_pos hR (1 - δ); positivity
  have := Real.rpow_pos_of_pos this δ⁻¹
  rw [div_lt_one (by positivity)]
  linarith

/-- LS, p. 1188: "there is a unique equilibrium for every `δ ≥ 1`": revenue is strictly decreasing
on `(0, 1)`, so (28.7.8) has at most one root there. -/
theorem revenue_unique {δ g R₁ R₂ : ℝ} (hβ : 0 < β) (hδ : 1 ≤ δ) (h1 : 0 < R₁) (h1' : R₁ < 1)
    (h2 : 0 < R₂) (h2' : R₂ < 1) (e1 : revenue β δ R₁ = g) (e2 : revenue β δ R₂ = g) :
    R₁ = R₂ := by
  have anti : ∀ a b, 0 < a → a < b → b < 1 → revenue β δ b < revenue β δ a := by
    intro a b ha hab hb
    have hm : mtilde β δ b ≤ mtilde β δ a := by
      rcases hδ.lt_or_eq with h | h
      · exact (money_demand_strictAnti hβ h ha (lt_trans ha hab : 0 < b) hab).le
      · rw [← h, money_demand_const, money_demand_const]
    have hpa := mtilde_pos (δ := δ) hβ ha
    have hpb := mtilde_pos (δ := δ) hβ (lt_trans ha hab)
    unfold revenue
    nlinarith
  rcases lt_trichotomy R₁ R₂ with h | h | h
  · linarith [anti R₁ R₂ h1 h h2']
  · exact h
  · linarith [anti R₂ R₁ h2 h h1']

/-- LS, (28.7.8) with `δ = 1`: the unique stationary equilibrium has `R = 1 - g(1 + β)/β`. -/
theorem revenue_root_log {g R : ℝ} (hβ : 0 < β) :
    revenue β 1 R = g ↔ R = 1 - g * (1 + β) / β := by
  unfold revenue
  rw [money_demand_const]
  have : (1 : ℝ) + β ≠ 0 := by linarith
  constructor <;> intro h
  · field_simp at h ⊢; linarith
  · rw [h]; field_simp; ring

/-- `m̃` is continuous on `(0, ∞)`. -/
theorem mtilde_continuousOn {δ : ℝ} (hβ : 0 < β) : ContinuousOn (mtilde β δ) (Set.Ioi 0) := by
  intro R hR
  have hR' : 0 < R := hR
  have hx : ContinuousAt (fun R => (β * R ^ (1 - δ)) ^ δ⁻¹) R := by
    have hpos : β * R ^ (1 - δ) ≠ 0 := by
      have := Real.rpow_pos_of_pos hR' (1 - δ); positivity
    exact (continuousAt_const.mul (Real.continuousAt_rpow_const R (1 - δ)
      (Or.inl hR'.ne'))).rpow_const (Or.inl hpos)
  have hx0 : 0 ≤ (β * R ^ (1 - δ)) ^ δ⁻¹ := Real.rpow_nonneg (by
    have := Real.rpow_pos_of_pos hR' (1 - δ); positivity) _
  exact (hx.div (continuousAt_const.add hx)
    (add_pos_of_pos_of_nonneg one_pos hx0).ne').continuousWithinAt

/-- Revenue is continuous on `(0, ∞)`. -/
theorem revenue_continuousOn {δ : ℝ} (hβ : 0 < β) : ContinuousOn (revenue β δ) (Set.Ioi 0) :=
  (mtilde_continuousOn hβ).mul (continuousOn_const.sub continuousOn_id)

/-- For `δ > 1`, revenue tends to `1` as `R → 0`. -/
theorem revenue_tendsto_gt_one {δ : ℝ} (hβ : 0 < β) (hδ : 1 < δ) :
    Tendsto (revenue β δ) (𝓝[>] 0) (𝓝 1) := by
  have he : (1 - δ) * δ⁻¹ < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (inv_pos.2 (by linarith))
  have hx : Tendsto (fun R => (β * R ^ (1 - δ)) ^ δ⁻¹) (𝓝[>] 0) atTop := by
    have := (tendsto_rpow_neg_nhdsGT_zero he).const_mul_atTop (Real.rpow_pos_of_pos hβ δ⁻¹)
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with R hR
    exact (mtilde_x_eq hβ hR).symm
  have hf : Tendsto (fun x : ℝ => x / (1 + x)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => 1 - (1 + x)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
        tendsto_id))
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    field_simp
    ring
  have h2 : Tendsto (fun R : ℝ => 1 - R) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun R : ℝ => 1 - R) (𝓝 0) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_id
    rw [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := (hf.comp hx).mul h2
  rw [mul_one] at this
  exact this

/-- LS, p. 1188 (existence for `δ > 1`): for every `g ∈ (0, 1)` there is exactly one `R ∈ (0,1)`
solving (28.7.8). -/
theorem revenue_exists_gt_one {δ g : ℝ} (hβ : 0 < β) (hδ : 1 < δ) (hg0 : 0 < g) (hg1 : g < 1) :
    ∃ R, 0 < R ∧ R < 1 ∧ revenue β δ R = g ∧
      ∀ R', 0 < R' → R' < 1 → revenue β δ R' = g → R' = R := by
  have hev : ∀ᶠ R in 𝓝[>] (0 : ℝ), g < revenue β δ R ∧ R ∈ Set.Ioo 0 1 :=
    ((revenue_tendsto_gt_one hβ hδ).eventually (lt_mem_nhds hg1)).and (Ioo_mem_nhdsGT one_pos)
  obtain ⟨R₀, hR₀, hR₀'⟩ := hev.exists
  have hcont : ContinuousOn (revenue β δ) (Set.Icc R₀ 1) :=
    (revenue_continuousOn hβ).mono fun x hx => Set.mem_Ioi.2 (lt_of_lt_of_le hR₀'.1 hx.1)
  have h1 : revenue β δ 1 = 0 := by unfold revenue; ring
  obtain ⟨R, hR, hRg⟩ := intermediate_value_Icc' hR₀'.2.le hcont ⟨by linarith, hR₀.le⟩
  have hR1 : R < 1 := by
    rcases hR.2.lt_or_eq with h | h
    · exact h
    · rw [h, h1] at hRg; linarith
  exact ⟨R, lt_of_lt_of_le hR₀'.1 hR.1, hR1, hRg, fun R' h1' h2' e =>
    revenue_unique hβ hδ.le h1' h2' (lt_of_lt_of_le hR₀'.1 hR.1) hR1 e hRg⟩

/-- For `δ < 1`, revenue tends to `0` as `R → 0`. -/
theorem revenue_tendsto_lt_one {δ : ℝ} (hβ : 0 < β) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (revenue β δ) (𝓝[>] 0) (𝓝 0) := by
  have he : 0 < (1 - δ) * δ⁻¹ := mul_pos (by linarith) (inv_pos.2 hδ0)
  have hx : Tendsto (fun R => (β * R ^ (1 - δ)) ^ δ⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => R ^ ((1 - δ) * δ⁻¹)) (𝓝 0) (𝓝 (0 ^ ((1 - δ) * δ⁻¹))) :=
      Real.continuousAt_rpow_const 0 _ (Or.inr he.le)
    rw [Real.zero_rpow he.ne'] at h1
    have h2 : Tendsto (fun R : ℝ => β ^ δ⁻¹ * R ^ ((1 - δ) * δ⁻¹)) (𝓝[>] 0)
        (𝓝 (β ^ δ⁻¹ * 0)) := (h1.const_mul _).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with R hR
    exact (mtilde_x_eq hβ hR).symm
  have hf : Tendsto (fun x : ℝ => x / (1 + x)) (𝓝 0) (𝓝 0) := by
    have : ContinuousAt (fun x : ℝ => x / (1 + x)) 0 :=
      continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
    simpa using this.tendsto
  have h2 : Tendsto (fun R : ℝ => 1 - R) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun R : ℝ => 1 - R) (𝓝 0) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_id
    rw [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := (hf.comp hx).mul h2
  rw [zero_mul] at this
  exact this

/-- LS, p. 1188 (Figure 28.7.2): for `δ < 1` there is a Laffer curve: revenue vanishes as `R → 0`
and at `R = 1`, so any deficit `g` below the revenue at some `R̂ ∈ (0, 1)` is financed by two
distinct stationary rates of return `R₁ < R̂ < R₂`. -/
theorem laffer_two_roots {δ g Rh : ℝ} (hβ : 0 < β) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hg : 0 < g)
    (hR0 : 0 < Rh) (hR1 : Rh < 1) (hgR : g < revenue β δ Rh) :
    ∃ R₁ R₂, 0 < R₁ ∧ R₁ < Rh ∧ Rh < R₂ ∧ R₂ < 1 ∧ revenue β δ R₁ = g ∧
      revenue β δ R₂ = g := by
  have hev : ∀ᶠ R in 𝓝[>] (0 : ℝ), revenue β δ R < g ∧ R ∈ Set.Ioo 0 Rh :=
    ((revenue_tendsto_lt_one hβ hδ0 hδ1).eventually (gt_mem_nhds hg)).and (Ioo_mem_nhdsGT hR0)
  obtain ⟨R₀, hR₀, hR₀'⟩ := hev.exists
  have hc1 : ContinuousOn (revenue β δ) (Set.Icc R₀ Rh) :=
    (revenue_continuousOn hβ).mono fun x hx => Set.mem_Ioi.2 (lt_of_lt_of_le hR₀'.1 hx.1)
  have hc2 : ContinuousOn (revenue β δ) (Set.Icc Rh 1) :=
    (revenue_continuousOn hβ).mono fun x hx => Set.mem_Ioi.2 (lt_of_lt_of_le hR0 hx.1)
  have h1 : revenue β δ 1 = 0 := by unfold revenue; ring
  obtain ⟨R₁, hR₁, e1⟩ := intermediate_value_Icc hR₀'.2.le hc1 ⟨hR₀.le, hgR.le⟩
  obtain ⟨R₂, hR₂, e2⟩ := intermediate_value_Icc' hR1.le hc2 ⟨by linarith, hgR.le⟩
  refine ⟨R₁, R₂, lt_of_lt_of_le hR₀'.1 hR₁.1, ?_, ?_, ?_, e1, e2⟩
  · rcases hR₁.2.lt_or_eq with h | h
    · exact h
    · rw [h] at e1; linarith
  · rcases hR₂.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at e2; linarith
  · rcases hR₂.2.lt_or_eq with h | h
    · exact h
    · rw [h, h1] at e2; linarith

/-- LS, (28.7.4)-(28.7.8), p. 1187: with power utility, a root `R > 0` of (28.7.8) gives
`c₀ = 1 - m̃(R)` satisfying (28.7.5) and (28.7.4) in the form `c₀^{-δ} = βR(1 - c₀ - g)^{-δ}`. -/
theorem eq_28_7_8_of_root {δ g R : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hR0 : 0 < R)
    (hroot : revenue β δ R = g) :
    R = (1 - (1 - mtilde β δ R) - g) / (1 - (1 - mtilde β δ R)) ∧
      (1 - mtilde β δ R) ^ (-δ) = β * R * (1 - (1 - mtilde β δ R) - g) ^ (-δ) := by
  have hm0 := mtilde_pos (δ := δ) hβ hR0
  have hm1 := mtilde_lt_one (δ := δ) hβ hR0
  set m := mtilde β δ R with hm
  have hg : 1 - (1 - m) - g = R * m := by unfold revenue at hroot; rw [← hm] at hroot; linarith
  refine ⟨?_, ?_⟩
  · rw [hg, sub_sub_cancel]; field_simp
  · rw [hg]
    have h7 := (eq_28_7_7 hβ hδ hR0 hm0 hm1).2 rfl
    have := (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < R * m) (-δ)).ne'
    rw [h7]
    field_simp

/-- LS, (28.7.7)-(28.7.8) and Definition 4, pp. 1186-1188: with power utility (`δ ≠ 1`), every
root `R ∈ (0, 1)` of `m̃(R)(1 - R) = g` with `g > 0` gives a competitive equilibrium with
`c₀ = 1 - m̃(R)`. -/
theorem power_definition_4 {δ g R MNi : ℝ} (hδ : 0 < δ) (hδ1 : δ ≠ 1) (h0 : 0 < β)
    (h1 : β < 1) (hg : 0 < g) (hR0 : 0 < R) (hroot : revenue β δ R = g) (hMN : 0 < MNi) :
    Definition4 (powerUtility δ hδ hδ1) β g MNi
      (fun t => MNi / (1 - (1 - mtilde β δ R) - g) / R ^ t)
      (fun t => (1 - (1 - mtilde β δ R)) * (MNi / (1 - (1 - mtilde β δ R) - g) / R ^ t))
      (per2 (1 - mtilde β δ R) (1 - (1 - mtilde β δ R) - g))
      (per2 (1 - (1 - mtilde β δ R) - g) (1 - mtilde β δ R))
      (fun t => per2 1 0 t * ((1 - (1 - mtilde β δ R)) *
        (MNi / (1 - (1 - mtilde β δ R) - g) / R ^ t)))
      (fun t => per2 0 1 t * ((1 - (1 - mtilde β δ R)) *
        (MNi / (1 - (1 - mtilde β δ R) - g) / R ^ t))) 0 MNi := by
  have hm0 := mtilde_pos (δ := δ) h0 hR0
  have hm1 := mtilde_lt_one (δ := δ) h0 hR0
  obtain ⟨h5, h4⟩ := eq_28_7_8_of_root (g := g) h0 hδ hR0 hroot
  have hgm : g < mtilde β δ R := by
    unfold revenue at hroot; nlinarith
  exact definition_4_equilibrium (powerUtility δ hδ hδ1) h0 h1 hg (by linarith) (by linarith)
    h5 h4 hMN

/-- LS, p. 1190: the odd agents' marginal rate of substitution in the equilibrium with
inflationary finance is `u'(c₀)/(βu'(1 - c₀ - g)) = R`. -/
theorem legal_mrs_odd {c₀ g R : ℝ} (h0 : 0 < β) (hpos : 0 < 1 - c₀ - g)
    (h4 : U.du c₀ = β * R * U.du (1 - c₀ - g)) :
    U.du c₀ / (β * U.du (1 - c₀ - g)) = R := by
  have := (U.du_pos _ hpos).ne'
  rw [h4]
  field_simp

/-- LS, p. 1191: the even agents' marginal rate of substitution is
`u'(1 - c₀ - g)/(βu'(c₀)) = 1/(β²R) > 1` (because `R < 1`). -/
theorem legal_mrs_even {c₀ g R : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (hpos : 0 < 1 - c₀ - g) (hR0 : 0 < R) (hR1 : R < 1)
    (h4 : U.du c₀ = β * R * U.du (1 - c₀ - g)) :
    U.du (1 - c₀ - g) / (β * U.du c₀) = 1 / (β ^ 2 * R) ∧ 1 < 1 / (β ^ 2 * R) := by
  have := (U.du_pos _ hpos).ne'
  refine ⟨?_, ?_⟩
  · rw [h4]; field_simp
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith

/-- The utilities of the periodic allocation (28.7.3) as functions of `c`. -/
noncomputable def legalUo (U : Utility) (β g c : ℝ) : ℝ := U.u c + β * U.u (1 - c - g)

/-- The even agents' two-period utility index. -/
noncomputable def legalUe (U : Utility) (β g c : ℝ) : ℝ := U.u (1 - c - g) + β * U.u c

/-- LS, §28.8, pp. 1189-1192: in the equilibrium with inflationary finance (`g > 0`, so `R < 1`),
there is `c₀' < c₀` such that the periodic allocation `(c₀', 1 - c₀' - g)`, which raises the
same revenue `g`, gives both odd and even agents strictly higher utility. -/
theorem legal_pareto_improvement (h0 : 0 < β) (h1 : β < 1) {c₀ g R : ℝ} (hc0 : 0 < c₀)
    (hpos : 0 < 1 - c₀ - g) (hR0 : 0 < R) (hR1 : R < 1)
    (h4 : U.du c₀ = β * R * U.du (1 - c₀ - g)) :
    ∃ c₀', 0 < c₀' ∧ c₀' < c₀ ∧ legalUo U β g c₀ < legalUo U β g c₀' ∧
      legalUe U β g c₀ < legalUe U β g c₀' := by
  have hu := U.du_pos _ hpos
  have hu0 := U.du_pos _ hc0
  have hdo : HasDerivAt (legalUo U β g) (U.du c₀ - β * U.du (1 - c₀ - g)) c₀ := by
    have a := U.hasDeriv c₀ hc0
    have b := (U.hasDeriv (1 - c₀ - g) hpos).comp c₀
      (((hasDerivAt_id c₀).const_sub 1).sub_const g)
    have := a.add (b.const_mul β)
    unfold legalUo
    convert this using 1
    · funext x; simp
    · ring
  have hde : HasDerivAt (legalUe U β g) (-U.du (1 - c₀ - g) + β * U.du c₀) c₀ := by
    have a := U.hasDeriv c₀ hc0
    have b := (U.hasDeriv (1 - c₀ - g) hpos).comp c₀
      (((hasDerivAt_id c₀).const_sub 1).sub_const g)
    have := b.add (a.const_mul β)
    unfold legalUe
    convert this using 1
    · funext x; simp [Function.comp_def]
    · ring
  have dneg1 : U.du c₀ - β * U.du (1 - c₀ - g) < 0 := by rw [h4]; nlinarith
  have dneg2 : -U.du (1 - c₀ - g) + β * U.du c₀ < 0 := by
    rw [h4]
    have : β * (β * R) < 1 := by nlinarith
    nlinarith
  have e1 := hdo.tendsto_slope_zero_left.eventually (gt_mem_nhds dneg1)
  have e2 := hde.tendsto_slope_zero_left.eventually (gt_mem_nhds dneg2)
  have e3 : ∀ᶠ ε in 𝓝[<] (0 : ℝ), ε ∈ Set.Ioo (-c₀) 0 := Ioo_mem_nhdsLT (by linarith)
  obtain ⟨ε, ⟨h5, h6⟩, h7⟩ := (e1.and e2 |>.and e3).exists
  simp only [smul_eq_mul] at h5 h6
  have hε : ε < 0 := h7.2
  refine ⟨c₀ + ε, by linarith [h7.1], by linarith, ?_, ?_⟩
  · have := (mul_neg_iff.1 h5)
    rcases this with h | h
    · exact absurd h.1 (not_lt.2 (inv_nonpos.2 hε.le))
    · linarith [h.2]
  · have := (mul_neg_iff.1 h6)
    rcases this with h | h
    · exact absurd h.1 (not_lt.2 (inv_nonpos.2 hε.le))
    · linarith [h.2]

/-- LS, pp. 1190-1192: the improving allocation is implemented by a minimum saving `F = 1 - c₀'`
at the return `R' = (1 - c₀' - g)/(1 - c₀')`, which exceeds `R`; the odd agent's point
`(1 - F, R'F)` lies on the post-government feasibility line `c_t + c_{t+1} = 1 - g`. -/
theorem legal_scheme_return {c₀ c₀' g : ℝ} (hg : 0 < g) (hc : c₀' < c₀)
    (hpos : 0 < 1 - c₀ - g) :
    (1 - c₀ - g) / (1 - c₀) < (1 - c₀' - g) / (1 - c₀') ∧
      (1 - (1 - c₀')) + (1 - c₀' - g) / (1 - c₀') * (1 - c₀') = 1 - g := by
  have h1 : 0 < 1 - c₀ := by linarith
  have h2 : 0 < 1 - c₀' := by linarith
  constructor
  · rw [div_lt_div_iff₀ h1 h2]; nlinarith
  · field_simp; ring

/-- LS, p. 1192 (misprint): the budget line through the endowment point `(1, 0)` is
`c₁ = R(1 - c₀)`; the printed `c₁ = (1 - R)c₀` misses `(1, 0)` whenever `R ≠ 1`. -/
theorem legal_budget_line_misprint {R : ℝ} (hR : R ≠ 1) :
    R * (1 - 1) = 0 ∧ (1 - R) * 1 ≠ 0 := by
  refine ⟨by ring, ?_⟩
  rw [mul_one]
  exact sub_ne_zero.2 (Ne.symm hR)

end LS.CreditCurrency
