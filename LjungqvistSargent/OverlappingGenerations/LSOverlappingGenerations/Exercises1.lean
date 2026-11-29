/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSOverlappingGenerations.Money
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Exercise 9.1: a CRRA overlapping generations economy with fiat money

LS, Exercise 9.1, pp. 366–367. Constant population, endowment `(w₁, w₂)` with `0 < w₂ < w₁`,
utility `u(c) = c^{1−γ}/(1 − γ)` (`ln c` at `γ = 1`, `lsCRRA`), currency stock `M` held by the
initial old. We work per capita: `M` is the stock per young agent (the book's `M/N`).

* Preliminaries: `lsCRRA` is strictly concave on `(0, ∞)` with derivative `c^{−γ} > 0`
  (`ls_crra_hyps`); for any concave `u` with `u' > 0`, an interior money holding is optimal iff
  `ν_{t+1}u′(c_{t+1}) = νₜu′(cₜ)` (`ls_ex_money_foc`).
* (a) The saving function at gross return `R` is `s(R) = (R^{1/γ}w₁ − w₂)/(R + R^{1/γ})`
  (`exercise_9_1_a`).
* (b) Equilibria with valued currency are the sequences of real balances `xₜ = νₜM ∈ (0, w₁)` with
  `x_{t+1}(w₂ + x_{t+1})^{−γ} = xₜ(w₁ − xₜ)^{−γ}` (`exercise_9_1_b`).
* (c)–(d) The unique stationary equilibrium has `x = (w₁ − w₂)/2`, i.e. `p = 2M/(w₁ − w₂)` and
  return `R = 1`, for every `γ > 0` (`exercise_9_1_d`).
* (e) For `γ = 1` the equilibria are `pₜ = 2M/(w₁ − w₂) + c(w₁/w₂)ᵗ`, `c ≥ 0`
  (`exercise_9_1_e_log`); for every `γ > 0` every `x₁ ∈ (0, (w₁ − w₂)/2]` starts an equilibrium
  (by the intermediate value theorem, `exercise_9_1_e`): a continuum.
* (f) Along any equilibrium with `xₜ → 0` the return on currency tends to the autarky marginal
  rate `u′(w₁)/u′(w₂) = (w₂/w₁)^γ < 1` (`exercise_9_1_f_limit`); for `0 < γ ≤ 1` every
  nonstationary equilibrium has `xₜ ↓ 0` (`exercise_9_1_f`).

Departure: for `γ > 1` the map `y ↦ y(w₂ + y)^{−γ}` is not monotone; the convergence `xₜ → 0`
of (f) is proved for `γ ≤ 1`, the limit of the return for every `γ` once `xₜ → 0`.
-/

namespace LS.OverlappingGenerations

open Filter Topology

/-- LS, Exercise 9.1, p. 366: CRRA utility `u(c) = c^{1−γ}/(1 − γ)`, with `u(c) = ln c` at
`γ = 1`. -/
noncomputable def lsCRRA (γ c : ℝ) : ℝ := if γ = 1 then Real.log c else c ^ (1 - γ) / (1 - γ)

/-- At `γ = 1` CRRA utility is `ln`. -/
theorem ls_crra_one : lsCRRA 1 = Real.log := by
  funext c; simp [lsCRRA]

/-- The derivative of CRRA utility is `c^{−γ}`. -/
theorem ls_crra_hasDerivAt (γ : ℝ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (lsCRRA γ) (c ^ (-γ)) c := by
  by_cases h : γ = 1
  · subst h
    rw [ls_crra_one, Real.rpow_neg_one]
    exact Real.hasDerivAt_log hc.ne'
  · have e : lsCRRA γ = fun x => x ^ (1 - γ) / (1 - γ) := by funext x; simp [lsCRRA, h]
    rw [e]
    have h1 : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have := (Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl hc.ne')).div_const (1 - γ)
    convert this using 1
    rw [show 1 - γ - 1 = -γ by ring]
    field_simp

/-- **CRRA utility satisfies the standing hypotheses** (LS, Exercise 9.1): for `γ > 0` it is
strictly concave on `(0, ∞)`, with derivative `c^{−γ} > 0`. -/
theorem ls_crra_hyps {γ : ℝ} (hγ : 0 < γ) :
    StrictConcaveOn ℝ (Set.Ioi 0) (lsCRRA γ) ∧
      (∀ c : ℝ, 0 < c → HasDerivAt (lsCRRA γ) (c ^ (-γ)) c) ∧
      ∀ c : ℝ, 0 < c → 0 < c ^ (-γ) := by
  refine ⟨?_, fun c hc => ls_crra_hasDerivAt γ hc, fun c hc => Real.rpow_pos_of_pos hc _⟩
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0)
  · exact fun c hc => (ls_crra_hasDerivAt γ hc).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro a ha b hb hab
    rw [(ls_crra_hasDerivAt γ ha).deriv, (ls_crra_hasDerivAt γ hb).deriv]
    exact Real.rpow_lt_rpow_of_neg ha hab (by linarith)

/-- `x ↦ x^{−γ}` is injective on `(0, ∞)` for `γ > 0`. -/
theorem ls_rpow_neg_inj {γ a b : ℝ} (hγ : 0 < γ) (ha : 0 < a) (hb : 0 < b)
    (h : a ^ (-γ) = b ^ (-γ)) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (Real.rpow_lt_rpow_of_neg ha hab (by linarith)).ne'
  · exact hab
  · exact absurd h (Real.rpow_lt_rpow_of_neg hb hab (by linarith)).ne

/-- **The first-order condition for money holdings** (LS, §9.4 and Exercise 9.1). For `u`
concave with `u′ > 0` on `(0, ∞)`, `ν₁, ν₂ > 0` and `m > 0`, holding `m` is optimal iff
consumption is positive and `ν₂u′(e₂ + ν₂m) = ν₁u′(e₁ − ν₁m)`. -/
theorem ls_ex_money_foc {u u' : ℝ → ℝ} {ν₁ ν₂ e₁ e₂ m : ℝ} (hc : ConcaveOn ℝ (Set.Ioi 0) u)
    (hd : ∀ c, 0 < c → HasDerivAt u (u' c) c) (hp : ∀ c, 0 < c → 0 < u' c) (hν₁ : 0 < ν₁)
    (hν₂ : 0 < ν₂) (hm : 0 < m) :
    lsMoneyOpt u ν₁ ν₂ e₁ e₂ m ↔
      0 < e₁ - ν₁ * m ∧ 0 < e₂ + ν₂ * m ∧ ν₂ * u' (e₂ + ν₂ * m) = ν₁ * u' (e₁ - ν₁ * m) := by
  rw [ls_moneyOpt_iff_householdOpt hc (ls_strictMonoOn_of_deriv hd hp) hν₁ hν₂ hm,
    ls_householdOpt_normalise (inv_pos.2 hν₁), eq_9_2_5 hc hd hp]
  have hr : ν₂⁻¹ / ν₁⁻¹ = ν₁ / ν₂ := by field_simp
  rw [hr]
  constructor
  · rintro ⟨hx, hy, -, h⟩
    have hux := hp _ hx
    refine ⟨hx, hy, ?_⟩
    rw [div_eq_div_iff hux.ne' hν₂.ne'] at h
    linarith
  · rintro ⟨hx, hy, h⟩
    have hux := hp _ hx
    refine ⟨hx, hy, by field_simp; ring, ?_⟩
    rw [div_eq_div_iff hux.ne' hν₂.ne']
    linarith

/-- **Exercise 9.1(a): the saving function** (LS, p. 367). With CRRA utility, `γ > 0`, gross
return `R > 0` on currency and an interior saving `s > 0`, `s` is optimal iff
`s = (R^{1/γ}w₁ − w₂)/(R + R^{1/γ})`. -/
theorem exercise_9_1_a {γ R w₁ w₂ s : ℝ} (hγ : 0 < γ) (hR : 0 < R) (hs : 0 < s)
    (h1 : 0 < w₁ - s) (h2 : 0 < w₂ + R * s) :
    lsMoneyOpt (lsCRRA γ) 1 R w₁ w₂ s ↔
      s = (R ^ (1 / γ) * w₁ - w₂) / (R + R ^ (1 / γ)) := by
  obtain ⟨hc, hd, hp⟩ := ls_crra_hyps hγ
  rw [ls_ex_money_foc hc.concaveOn hd hp one_pos hR hs]
  simp only [one_mul]
  have hK : 0 < R ^ (1 / γ) := Real.rpow_pos_of_pos hR _
  have hKγ : (R ^ (1 / γ)) ^ (-γ) = R⁻¹ := by
    rw [← Real.rpow_mul hR.le, show 1 / γ * -γ = -1 by field_simp, Real.rpow_neg_one]
  -- the condition `R(w₂ + Rs)^{−γ} = (w₁ − s)^{−γ}` is `w₂ + Rs = R^{1/γ}(w₁ − s)`
  have key : R * (w₂ + R * s) ^ (-γ) = (w₁ - s) ^ (-γ) ↔
      w₂ + R * s = R ^ (1 / γ) * (w₁ - s) := by
    have e : (R ^ (1 / γ) * (w₁ - s)) ^ (-γ) = R⁻¹ * (w₁ - s) ^ (-γ) := by
      rw [Real.mul_rpow hK.le h1.le, hKγ]
    constructor
    · intro h
      refine ls_rpow_neg_inj hγ h2 (by positivity) ?_
      rw [e, ← h]; field_simp
    · intro h
      rw [h, e]; field_simp
  rw [key]
  have hden : 0 < R + R ^ (1 / γ) := by positivity
  constructor
  · rintro ⟨-, -, h⟩
    rw [eq_div_iff hden.ne']
    linarith
  · intro h
    refine ⟨h1, h2, ?_⟩
    rw [eq_div_iff hden.ne'] at h
    linarith

/-- LS, Exercise 9.1(b), p. 367: an equilibrium with valued fiat currency is a money equilibrium
of the CRRA economy (`lsMoneyEquilibrium`) with `νₜ > 0` for all `t ≥ 1`. -/
def lsEx91Equilibrium (γ w₁ w₂ M : ℝ) (ν cy co : ℕ → ℝ) : Prop :=
  lsMoneyEquilibrium (lsCRRA γ) (fun _ => w₁) (fun _ => w₂) M ν cy co ∧ lsMonetary ν

/-- LS, Exercise 9.1(c), p. 367: a stationary equilibrium with valued fiat currency has a
constant value of currency. -/
def lsEx91Stationary (γ w₁ w₂ M : ℝ) (ν cy co : ℕ → ℝ) : Prop :=
  lsEx91Equilibrium γ w₁ w₂ M ν cy co ∧ ∀ t ≥ 1, ν t = ν 1

/-- **Exercise 9.1(b): equilibria in real balances** (LS, p. 367). For `γ, M > 0` and positive
values of currency `ν`, with the money-equilibrium allocation, `ν` is an equilibrium iff the
real balances `xₜ = νₜM` satisfy `xₜ < w₁`, `w₂ + x_{t+1} > 0` and
`x_{t+1}(w₂ + x_{t+1})^{−γ} = xₜ(w₁ − xₜ)^{−γ}`. -/
theorem exercise_9_1_b {γ w₁ w₂ M : ℝ} {ν : ℕ → ℝ} (hγ : 0 < γ) (hM : 0 < M)
    (hν : ∀ t ≥ 1, 0 < ν t) :
    lsEx91Equilibrium γ w₁ w₂ M ν (fun i => w₁ - ν i * M) (fun t => w₂ + ν t * M) ↔
      ∀ t ≥ 1, 0 < w₁ - ν t * M ∧ 0 < w₂ + ν (t + 1) * M ∧
        ν (t + 1) * M * (w₂ + ν (t + 1) * M) ^ (-γ) = ν t * M * (w₁ - ν t * M) ^ (-γ) := by
  obtain ⟨hc, hd, hp⟩ := ls_crra_hyps hγ
  have foc := fun t (ht : t ≥ 1) => ls_ex_money_foc (e₁ := w₁) (e₂ := w₂) hc.concaveOn hd hp
    (hν t ht) (hν (t + 1) (by omega)) hM
  constructor
  · rintro ⟨⟨-, -, h⟩, -⟩ t ht
    obtain ⟨h1, h2, h3⟩ := (foc t ht).1 (h t ht).1
    refine ⟨h1, by simpa [mul_comm] using h2, ?_⟩
    rw [mul_comm (ν (t + 1)) M] at h3 ⊢
    rw [mul_comm (ν t) M]
    calc M * ν (t + 1) * (w₂ + M * ν (t + 1)) ^ (-γ)
        = M * (ν (t + 1) * (w₂ + M * ν (t + 1)) ^ (-γ)) := by ring
      _ = M * (ν t * (w₁ - ν t * M) ^ (-γ)) := by rw [h3]
      _ = M * ν t * (w₁ - M * ν t) ^ (-γ) := by rw [mul_comm (ν t) M]; ring
  · intro h
    refine ⟨⟨fun t ht => (hν t ht).le, rfl, fun i hi => ⟨(foc i hi).2 ⟨(h i hi).1, ?_, ?_⟩,
      rfl, rfl⟩⟩, hν⟩
    · simpa [mul_comm] using (h i hi).2.1
    · have h3 := (h i hi).2.2
      have e1 : ν (i + 1) * M * (w₂ + ν (i + 1) * M) ^ (-γ) =
          M * (ν (i + 1) * (w₂ + M * ν (i + 1)) ^ (-γ)) := by rw [mul_comm M (ν (i + 1))]; ring
      have e2 : ν i * M * (w₁ - ν i * M) ^ (-γ) = M * (ν i * (w₁ - ν i * M) ^ (-γ)) := by ring
      rw [e1, e2] at h3
      have := mul_left_cancel₀ hM.ne' h3
      rw [mul_comm M (ν (i + 1))] at this
      exact this

/-- **Exercise 9.1(c)–(d): the stationary equilibrium** (LS, p. 367). For `γ, M > 0` and
`0 < w₂ < w₁`, the constant value of currency `ν = (w₁ − w₂)/(2M)` (price level
`p = 2M/(w₁ − w₂)`, return `1`, consumption `((w₁ + w₂)/2, (w₁ + w₂)/2)`) is a stationary
equilibrium, and every stationary equilibrium has this value of currency. -/
theorem exercise_9_1_d {γ w₁ w₂ M : ℝ} (hγ : 0 < γ) (hM : 0 < M) (hw₂ : 0 < w₂) (hw : w₂ < w₁) :
    lsEx91Stationary γ w₁ w₂ M (fun _ => (w₁ - w₂) / (2 * M)) (fun _ => (w₁ + w₂) / 2)
        (fun _ => (w₁ + w₂) / 2) ∧
      ∀ ν : ℕ → ℝ, lsEx91Stationary γ w₁ w₂ M ν (fun i => w₁ - ν i * M)
        (fun t => w₂ + ν t * M) → ∀ t ≥ 1, ν t = (w₁ - w₂) / (2 * M) := by
  have hx : (w₁ - w₂) / (2 * M) * M = (w₁ - w₂) / 2 := by field_simp
  have hν0 : 0 < (w₁ - w₂) / (2 * M) := div_pos (by linarith) (by positivity)
  constructor
  · have key := (exercise_9_1_b (w₁ := w₁) (w₂ := w₂) (ν := fun _ => (w₁ - w₂) / (2 * M)) hγ hM
      (fun _ _ => hν0)).2 fun t _ => by
        simp only [hx]
        refine ⟨by linarith, by linarith, ?_⟩
        rw [show w₂ + (w₁ - w₂) / 2 = w₁ - (w₁ - w₂) / 2 by ring]
    have e1 : (fun i : ℕ => w₁ - (fun _ : ℕ => (w₁ - w₂) / (2 * M)) i * M) =
        fun _ => (w₁ + w₂) / 2 := by funext i; simp only [hx]; ring
    have e2 : (fun t : ℕ => w₂ + (fun _ : ℕ => (w₁ - w₂) / (2 * M)) t * M) =
        fun _ => (w₁ + w₂) / 2 := by funext i; simp only [hx]; ring
    rw [e1, e2] at key
    exact ⟨key, fun _ _ => rfl⟩
  · rintro ν ⟨he, hst⟩ t ht
    have hν := he.2
    have h := (exercise_9_1_b hγ hM hν).1 he 1 le_rfl
    rw [hst 2 (by omega)] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hx0 : 0 < ν 1 * M := mul_pos (hν 1 le_rfl) hM
    have h4 := mul_left_cancel₀ hx0.ne' h3
    have h5 := ls_rpow_neg_inj hγ h2 h1 h4
    rw [hst t ht, eq_div_iff (by positivity)]
    linarith

/-- **Exercise 9.1(e), log utility** (LS, p. 367). With `γ = 1`, `0 < w₂ < w₁`, `M > 0`, positive
price levels `p` with the money-equilibrium allocation form an equilibrium iff
`pₜ = 2M/(w₁(1 − w₂/w₁)) + c(w₁/w₂)ᵗ` for some `c ≥ 0`: a one-parameter continuum. -/
theorem exercise_9_1_e_log {w₁ w₂ M : ℝ} {p : ℕ → ℝ} (hM : 0 < M) (hw₂ : 0 < w₂) (hw : w₂ < w₁)
    (hp : ∀ t ≥ 1, 0 < p t) :
    lsEx91Equilibrium 1 w₁ w₂ M (fun t => (p t)⁻¹) (fun i => w₁ - (p i)⁻¹ * M)
        (fun t => w₂ + (p t)⁻¹ * M) ↔
      ∃ c, 0 ≤ c ∧ ∀ t ≥ 1, p t = 2 * M / (w₁ * (1 - w₂ / w₁)) + c * (w₁ / w₂) ^ t := by
  have hw₁ : 0 < w₁ := hw₂.trans hw
  unfold lsEx91Equilibrium
  rw [ls_crra_one, ls_log_monetary_iff hM hw₁ hw₂ hp, ← eq_9_4_8 hM hw hw₂]
  constructor
  · rintro ⟨h, -⟩; exact ⟨hp, h⟩
  · rintro ⟨-, h⟩; exact ⟨h, fun t ht => inv_pos.2 (hp t ht)⟩

/-- The young's "offer" map `B(y) = y(w₂ + y)^{−γ}` is strictly increasing on `[0, ∞)` for
`0 < γ ≤ 1` and `w₂ > 0`. -/
theorem ls_ex91_B_strictMono {γ w₂ : ℝ} (hγ1 : γ ≤ 1) (hw₂ : 0 < w₂) :
    StrictMonoOn (fun y : ℝ => y * (w₂ + y) ^ (-γ)) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  simp only
  have hb0 : 0 < b := ha.trans_lt hab
  have hwa : 0 < w₂ + a := by linarith
  have hwb : 0 < w₂ + b := by linarith
  rcases ha.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact mul_pos hb0 (Real.rpow_pos_of_pos hwb _)
  · -- `a/b < (w₂ + a)/(w₂ + b) ≤ ((w₂ + a)/(w₂ + b))^γ`
    set r := (w₂ + a) / (w₂ + b) with hr
    have hr0 : 0 < r := div_pos hwa hwb
    have hr1 : r ≤ 1 := by rw [hr, div_le_one hwb]; linarith
    have hrγ : r ≤ r ^ γ := by
      have := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hγ1
      rwa [Real.rpow_one] at this
    have hab' : a / b < r := by
      rw [hr, div_lt_div_iff₀ hb0 hwb]; nlinarith
    have e : (w₂ + a) ^ (-γ) = (w₂ + b) ^ (-γ) * (r ^ γ)⁻¹ := by
      rw [hr, Real.div_rpow hwa.le hwb.le, Real.rpow_neg hwa.le, Real.rpow_neg hwb.le]
      have : 0 < (w₂ + b) ^ γ := Real.rpow_pos_of_pos hwb _
      field_simp
    rw [e]
    have hpos : 0 < (w₂ + b) ^ (-γ) := Real.rpow_pos_of_pos hwb _
    have hrγ0 : 0 < r ^ γ := Real.rpow_pos_of_pos hr0 _
    have : a * (r ^ γ)⁻¹ < b := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hrγ0]
      have : a < b * r := by rw [div_lt_iff₀ hb0] at hab'; linarith
      nlinarith
    calc a * ((w₂ + b) ^ (-γ) * (r ^ γ)⁻¹) = (a * (r ^ γ)⁻¹) * (w₂ + b) ^ (-γ) := by ring
      _ < b * (w₂ + b) ^ (-γ) := mul_lt_mul_of_pos_right this hpos

/-- For `0 < x < (w₁ − w₂)/2`: `x(w₁ − x)^{−γ} < x(w₂ + x)^{−γ}` (the old are poorer than the
young at the stationary point only from `x = (w₁ − w₂)/2` on). -/
theorem ls_ex91_A_lt_B {γ w₁ w₂ x : ℝ} (hγ : 0 < γ) (hw₂ : 0 < w₂) (hx : 0 < x)
    (hxs : x < (w₁ - w₂) / 2) : x * (w₁ - x) ^ (-γ) < x * (w₂ + x) ^ (-γ) :=
  mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg (by linarith) (by linarith) (by linarith)) hx

/-- **Exercise 9.1(e): a continuum of equilibria** (LS, p. 367). For `γ > 0`, `M > 0` and
`w₂ > 0`, every initial real balance `x₁ ∈ (0, (w₁ − w₂)/2]` starts an equilibrium with valued
currency: there is `ν` with `ν₁M = x₁`. -/
theorem exercise_9_1_e {γ w₁ w₂ M x₁ : ℝ} (hγ : 0 < γ) (hM : 0 < M)
    (hw₂ : 0 < w₂) (hx₁ : 0 < x₁) (hx₁s : x₁ ≤ (w₁ - w₂) / 2) :
    ∃ ν : ℕ → ℝ, ν 1 * M = x₁ ∧
      lsEx91Equilibrium γ w₁ w₂ M ν (fun i => w₁ - ν i * M) (fun t => w₂ + ν t * M) := by
  set B : ℝ → ℝ := fun y => y * (w₂ + y) ^ (-γ) with hB
  set A : ℝ → ℝ := fun x => x * (w₁ - x) ^ (-γ) with hA
  -- one step: from `x ∈ (0, x*]` to `y ∈ (0, x]` with `B y = A x`
  have step : ∀ x, 0 < x ∧ x ≤ (w₁ - w₂) / 2 → ∃ y, (0 < y ∧ y ≤ x) ∧ B y = A x := by
    rintro x ⟨hx, hxs⟩
    have hcont : ContinuousOn B (Set.Icc 0 x) := by
      intro y hy
      have : 0 < w₂ + y := by linarith [hy.1]
      exact (continuousAt_id.mul ((continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl this.ne'))).continuousWithinAt
    have hAx : A x ≤ B x := by
      rcases hxs.lt_or_eq with h | h
      · exact (ls_ex91_A_lt_B hγ hw₂ hx h).le
      · simp only [hA, hB]; rw [show w₁ - x = w₂ + x by rw [h]; ring]
    have hA0 : 0 < A x := mul_pos hx (Real.rpow_pos_of_pos (by linarith) _)
    obtain ⟨y, hy, hBy⟩ := intermediate_value_Icc hx.le hcont
      ⟨by simp only [hB, zero_mul]; exact hA0.le, hAx⟩
    refine ⟨y, ⟨?_, hy.2⟩, hBy⟩
    rcases hy.1.eq_or_lt with h | h
    · rw [← h] at hBy; simp only [hB, zero_mul] at hBy; linarith
    · exact h
  choose! nx hnx using step
  set x : ℕ → ℝ := fun k => nx^[k] x₁ with hxdef
  have hinv : ∀ k, 0 < x k ∧ x k ≤ (w₁ - w₂) / 2 := by
    intro k
    induction k with
    | zero => exact ⟨hx₁, hx₁s⟩
    | succ k ih =>
      have h := (hnx (x k) ih).1
      simp only [hxdef, Function.iterate_succ_apply'] at h ⊢
      exact ⟨h.1, h.2.trans ih.2⟩
  have hrec : ∀ k, B (x (k + 1)) = A (x k) := by
    intro k
    have h := (hnx (x k) (hinv k)).2
    simp only [hxdef, Function.iterate_succ_apply'] at h ⊢
    exact h
  refine ⟨fun t => x (t - 1) / M, by simp only [Nat.sub_self]; field_simp; rfl, ?_⟩
  have hν : ∀ t ≥ 1, 0 < x (t - 1) / M := fun t _ => div_pos (hinv _).1 hM
  refine (exercise_9_1_b hγ hM hν).2 fun t ht => ?_
  have e : ∀ k, x k / M * M = x k := fun k => by field_simp
  simp only [e, show t + 1 - 1 = t - 1 + 1 by omega]
  have h1 := hinv (t - 1)
  have h2 := hinv (t - 1 + 1)
  refine ⟨by linarith, by linarith, ?_⟩
  exact hrec (t - 1)

/-- **Exercise 9.1(f): the limiting return** (LS, p. 367). For `γ > 0` and `0 < w₂ < w₁`, along
any positive sequence of real balances with `x_{t+1}(w₂ + x_{t+1})^{−γ} = xₜ(w₁ − xₜ)^{−γ}` and
`xₜ → 0`, the gross return on currency `x_{t+1}/xₜ = ν_{t+1}/νₜ` tends to
`u′(w₁)/u′(w₂) = (w₂/w₁)^γ < 1`. -/
theorem exercise_9_1_f_limit {γ w₁ w₂ : ℝ} {x : ℕ → ℝ} (hγ : 0 < γ) (hw₂ : 0 < w₂)
    (hw : w₂ < w₁) (hx : ∀ k, 0 < x k ∧ x k < w₁)
    (hrec : ∀ k, x (k + 1) * (w₂ + x (k + 1)) ^ (-γ) = x k * (w₁ - x k) ^ (-γ))
    (hlim : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun k => x (k + 1) / x k) atTop (𝓝 ((w₂ / w₁) ^ γ)) ∧ (w₂ / w₁) ^ γ < 1 := by
  have hw₁ : 0 < w₁ := hw₂.trans hw
  have e : ∀ k, x (k + 1) / x k = (w₁ - x k) ^ (-γ) / (w₂ + x (k + 1)) ^ (-γ) := by
    intro k
    have h1 := (hx k).1
    have h2 : 0 < (w₂ + x (k + 1)) ^ (-γ) := Real.rpow_pos_of_pos (by linarith [(hx (k+1)).1]) _
    rw [div_eq_div_iff h1.ne' h2.ne', hrec k]; ring
  simp only [e]
  have l1 : Tendsto (fun k => (w₁ - x k) ^ (-γ)) atTop (𝓝 (w₁ ^ (-γ))) := by
    have := (tendsto_const_nhds (x := w₁)).sub hlim
    rw [sub_zero] at this
    exact this.rpow_const (Or.inl hw₁.ne')
  have l2 : Tendsto (fun k => (w₂ + x (k + 1)) ^ (-γ)) atTop (𝓝 (w₂ ^ (-γ))) := by
    have := (tendsto_const_nhds (x := w₂)).add ((tendsto_add_atTop_iff_nat 1).2 hlim)
    rw [add_zero] at this
    exact this.rpow_const (Or.inl hw₂.ne')
  have hlimv : w₁ ^ (-γ) / w₂ ^ (-γ) = (w₂ / w₁) ^ γ := by
    rw [Real.rpow_neg hw₁.le, Real.rpow_neg hw₂.le, Real.div_rpow hw₂.le hw₁.le]
    have := Real.rpow_pos_of_pos hw₁ γ
    have := Real.rpow_pos_of_pos hw₂ γ
    field_simp
  refine ⟨?_, ?_⟩
  · rw [← hlimv]
    exact l1.div l2 (Real.rpow_pos_of_pos hw₂ _).ne'
  · exact Real.rpow_lt_one (by positivity) (by rw [div_lt_one hw₁]; exact hw) hγ

/-- **Exercise 9.1(f): nonstationary equilibria** (LS, p. 367). For `0 < γ ≤ 1` and
`0 < w₂ < w₁`, every equilibrium path of real balances starting below the stationary value,
`x₁ < (w₁ − w₂)/2`, decreases to `0`, and its return on currency tends to `(w₂/w₁)^γ`. -/
theorem exercise_9_1_f {γ w₁ w₂ : ℝ} {x : ℕ → ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hw₂ : 0 < w₂)
    (hw : w₂ < w₁) (hx : ∀ k, 0 < x k ∧ x k < w₁)
    (hrec : ∀ k, x (k + 1) * (w₂ + x (k + 1)) ^ (-γ) = x k * (w₁ - x k) ^ (-γ))
    (h0 : x 0 < (w₁ - w₂) / 2) :
    StrictAnti x ∧ Tendsto x atTop (𝓝 0) ∧
      Tendsto (fun k => x (k + 1) / x k) atTop (𝓝 ((w₂ / w₁) ^ γ)) := by
  have hB := ls_ex91_B_strictMono hγ1 hw₂
  -- below the stationary value the sequence decreases
  have hdec : ∀ k, x (k + 1) < x k ∧ x k < (w₁ - w₂) / 2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, h0⟩
      by_contra hge
      push Not at hge
      have h1 := hB (Set.mem_Ici.2 (hx 0).1.le) (Set.mem_Ici.2 (hx 1).1.le)
      have h2 := ls_ex91_A_lt_B hγ hw₂ (hx 0).1 h0
      rcases hge.lt_or_eq with h | h
      · have := h1 h; simp only at this; linarith [hrec 0]
      · have h3 := hrec 0
        rw [← h] at h3; linarith
    | succ k ih =>
      have hlt : x (k + 1) < (w₁ - w₂) / 2 := ih.1.trans ih.2
      refine ⟨?_, hlt⟩
      by_contra hge
      push Not at hge
      have h1 := hB (Set.mem_Ici.2 (hx (k + 1)).1.le) (Set.mem_Ici.2 (hx (k + 2)).1.le)
      have h2 := ls_ex91_A_lt_B hγ hw₂ (hx (k + 1)).1 hlt
      rcases hge.lt_or_eq with h | h
      · have := h1 h; simp only at this; linarith [hrec (k + 1)]
      · have h3 := hrec (k + 1)
        rw [← h] at h3; linarith
  have hanti : StrictAnti x := strictAnti_nat_of_succ_lt fun k => (hdec k).1
  have hbdd : BddBelow (Set.range x) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hx k).1.le⟩
  have hL := tendsto_atTop_ciInf hanti.antitone hbdd
  set L := ⨅ k, x k with hLdef
  have hL0 : 0 ≤ L := le_ciInf fun k => (hx k).1.le
  have hLx : L < (w₁ - w₂) / 2 := (ciInf_le hbdd 0).trans_lt h0
  have hLzero : L = 0 := by
    by_contra hne
    have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hne)
    have l1 : Tendsto (fun k => x k * (w₁ - x k) ^ (-γ)) atTop (𝓝 (L * (w₁ - L) ^ (-γ))) :=
      hL.mul (((tendsto_const_nhds (x := w₁)).sub hL).rpow_const (Or.inl (by linarith)))
    have hL1 := (tendsto_add_atTop_iff_nat 1).2 hL
    have l2 : Tendsto (fun k => x (k + 1) * (w₂ + x (k + 1)) ^ (-γ)) atTop
        (𝓝 (L * (w₂ + L) ^ (-γ))) :=
      hL1.mul (((tendsto_const_nhds (x := w₂)).add hL1).rpow_const (Or.inl (by linarith)))
    simp only [hrec] at l2
    have heq := tendsto_nhds_unique l2 l1
    have h3 := mul_left_cancel₀ hLpos.ne' heq
    have h4 := ls_rpow_neg_inj hγ (by linarith) (by linarith) h3
    linarith
  rw [hLzero] at hL
  exact ⟨hanti, hL, (exercise_9_1_f_limit hγ hw₂ hw hx hrec hL).1⟩

end LS.OverlappingGenerations
