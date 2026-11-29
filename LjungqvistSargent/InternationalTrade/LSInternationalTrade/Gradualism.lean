/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue
import LSInternationalTrade.TariffGame

/-!
# Gradualism: the constrained Pareto frontier `P(v_L)`

Ljungqvist and Sargent (LS), §26.3.8–§26.3.9, pp. 1104–1110.

A *policy* is a pair of sequences `(t_n, e_n)` of tariffs in `[0, τ]` and bounded nonnegative
transfers. Its continuation values are `v_{L,n} = Σ_j βʲ r_L(t_{n+j}, e_{n+j})` and
`v_{S,n} = Σ_j βʲ r_S(t_{n+j}, e_{n+j})` (26.3.14). It is *sustainable* if at every date both
participation constraints (26.3.27b) and (26.3.27c) hold against reversion to the static Nash
equilibrium (`gr_Sust`). `P(v)` is the largest value of `S` over sustainable policies that give
`L` the value `v` (`gr_P`).

Proved, for `0 < β < 1` and `v*_L ≤ v**_L` (the book's standing assumption `β > β_c`):

* the domain of `P` is `[v^N_L, v_max]` with `v_max = v**_L + (u_L(t^N) − u_L(0))`
  (`gr_vL_ge_vN`, `gr_vL_le_vmax`);
* the closed form `P(v) = βW − v + g(c(v))`, where `c(v) = v − β(W − v^N_S)` and `g(c)` is the
  largest world welfare `u_W(t)` over tariffs with `u_L(t) ≥ c`; the maximum is attained
  (`gr_P_isGreatest`, `gr_P_eq`);
* region I and III: `P(v) = W − v` on `[v^N_L, v**_L]`, attained by free trade (`gr_P_frontier`);
  region II: for `v ∈ (v**_L, v_max]`, `P(v) = u_S(t*) + βv^N_S` with `t* ∈ (0, t^N]` solving
  `u_L(t*) = u_L(0) + v − v**_L`, strictly inside the frontier (`gr_P_regionII`);
* (26.3.31) `P(v**_L) > v^N_S` (`eq_26_3_31`);
* `P` is concave and strictly decreasing on its domain (`gr_P_concave`, `gr_P_strictAnti`);
* the functional equation (26.3.26)–(26.3.27) (`eq_26_3_26`).

Departures. (1) The book's region II is `v_L > v**_L`; the frontier ends at
`v_max = v**_L + u_L(t^N) − u_L(0)` and no sustainable policy gives more (`gr_vL_le_vmax`), and at
`v_max` the tariff is `t^N` (the book's `0 < t_L < t^N` holds for `v_L < v_max`). (2) The book
asserts concavity of `P` because "the constraint set is convex and the objective is concave"; the
objective `u_S(t) − e + βP(y)` is not concave in `t` for the Bond–Park `u_S` (`u_S'' > 0` for
`t > 1/2`, `gr_uS_not_concave`). Concavity holds because `u_L` and `u_W` are concave
(`gr_g_concave`).
-/

namespace LS.InternationalTrade

open Set

/-- A policy is admissible: tariffs in `[0, τ]` and bounded nonnegative transfers. -/
def gr_Adm (E : TGEnv) (t e : ℕ → ℝ) : Prop :=
  (∀ n, t n ∈ Icc 0 E.τ) ∧ (∀ n, 0 ≤ e n) ∧ ∃ K, ∀ n, e n ≤ K

/-- `L`'s continuation value at date `n`, (26.3.14): `Σ_j βʲ (u_L(t_{n+j}) + e_{n+j})`. -/
noncomputable def gr_vL (E : TGEnv) (β : ℝ) (t e : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' j, β ^ j * tg_rL E (t (n + j)) (e (n + j))

/-- `S`'s continuation value at date `n`, (26.3.14): `Σ_j βʲ (u_S(t_{n+j}) − e_{n+j})`. -/
noncomputable def gr_vS (E : TGEnv) (β : ℝ) (t e : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' j, β ^ j * tg_rS E (t (n + j)) (e (n + j))

/-- A policy is sustainable: at every date the participation constraints of `L` (26.3.27b) and
of `S` (26.3.27c) hold against a one-period deviation followed by Nash reversion. -/
def gr_Sust (E : TGEnv) (β : ℝ) (t e : ℕ → ℝ) : Prop :=
  gr_Adm E t e ∧ ∀ n, E.uL E.tN + e n + β * tg_vNL E β ≤ gr_vL E β t e n ∧
    E.uS (t n) + β * tg_vNS E β ≤ gr_vS E β t e n

/-- The constrained Pareto frontier (26.3.26): the largest value of `S` over sustainable policies
giving `L` the value `v`. -/
noncomputable def gr_P (E : TGEnv) (β v : ℝ) : ℝ :=
  sSup {x | ∃ t e, gr_Sust E β t e ∧ gr_vL E β t e 0 = v ∧ gr_vS E β t e 0 = x}

/-- Discounted sums of bounded sequences are summable. -/
theorem gr_summable {β M : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {f : ℕ → ℝ} (hf : ∀ j, |f j| ≤ M) :
    Summable (fun j => β ^ j * f j) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ0 hβ1).mul_right M) ?_
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 j)]
  exact mul_le_mul_of_nonneg_left (hf j) (pow_nonneg hβ0 j)

/-- The recursion `Σ βʲ f_j = f_0 + β Σ βʲ f_{j+1}`. -/
theorem gr_tsum_succ {β : ℝ} {f : ℕ → ℝ} (hs : Summable (fun j => β ^ j * f j)) :
    ∑' j, β ^ j * f j = f 0 + β * ∑' j, β ^ j * f (j + 1) := by
  rw [hs.tsum_eq_zero_add]
  have : ∀ j : ℕ, β ^ (j + 1) * f (j + 1) = β * (β ^ j * f (j + 1)) := by
    intro j
    ring
  simp only [this, tsum_mul_left, pow_zero, one_mul]

/-- `Σ βʲ c = c/(1 − β)`. -/
theorem gr_tsum_const {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (c : ℝ) :
    ∑' j : ℕ, β ^ j * c = c / (1 - β) := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]
  ring

/-- Payoffs of an admissible policy are bounded. -/
theorem gr_bound (E : TGEnv) {t e : ℕ → ℝ} (h : gr_Adm E t e) :
    ∃ M, ∀ n, |tg_rL E (t n) (e n)| ≤ M ∧ |tg_rS E (t n) (e n)| ≤ M ∧
      |E.uS (t n) + E.uL (t n)| ≤ M := by
  obtain ⟨K1, hK1⟩ := isCompact_Icc.exists_bound_of_continuousOn E.uL_cont
  obtain ⟨K2, hK2⟩ := isCompact_Icc.exists_bound_of_continuousOn E.uS_cont
  obtain ⟨K, hK⟩ := h.2.2
  refine ⟨K1 + K2 + |K|, fun n => ?_⟩
  have h1 := hK1 _ (h.1 n)
  have h2 := hK2 _ (h.1 n)
  rw [Real.norm_eq_abs] at h1 h2
  have he : |e n| ≤ |K| := by
    rw [abs_of_nonneg (h.2.1 n)]
    exact (hK n).trans (le_abs_self _)
  have hK1n : 0 ≤ K1 := (abs_nonneg _).trans h1
  have hK2n : 0 ≤ K2 := (abs_nonneg _).trans h2
  have hKn : 0 ≤ |K| := abs_nonneg _
  unfold tg_rL tg_rS
  refine ⟨(abs_add_le _ _).trans (by linarith), (abs_sub _ _).trans (by linarith),
    (abs_add_le _ _).trans (by linarith)⟩

/-- The continuation-value recursion `v_{L,n} = r_L(t_n, e_n) + βv_{L,n+1}`. -/
theorem gr_vL_rec (E : TGEnv) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {t e : ℕ → ℝ}
    (h : gr_Adm E t e) (n : ℕ) :
    gr_vL E β t e n = tg_rL E (t n) (e n) + β * gr_vL E β t e (n + 1) := by
  obtain ⟨M, hM⟩ := gr_bound E h
  unfold gr_vL
  rw [gr_tsum_succ (gr_summable hβ0 hβ1 (fun j => (hM (n + j)).1)), Nat.add_zero]
  refine congrArg (fun x => _ + β * x) (tsum_congr fun j => ?_)
  rw [show n + (j + 1) = n + 1 + j by omega]

/-- The continuation-value recursion `v_{S,n} = r_S(t_n, e_n) + βv_{S,n+1}`. -/
theorem gr_vS_rec (E : TGEnv) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {t e : ℕ → ℝ}
    (h : gr_Adm E t e) (n : ℕ) :
    gr_vS E β t e n = tg_rS E (t n) (e n) + β * gr_vS E β t e (n + 1) := by
  obtain ⟨M, hM⟩ := gr_bound E h
  unfold gr_vS
  rw [gr_tsum_succ (gr_summable hβ0 hβ1 (fun j => (hM (n + j)).2.1)), Nat.add_zero]
  refine congrArg (fun x => _ + β * x) (tsum_congr fun j => ?_)
  rw [show n + (j + 1) = n + 1 + j by omega]

/-- LS, p. 1111: no policy gives more than the unconstrained frontier,
`v_{L,n} + v_{S,n} = Σ βʲ u_W(t_{n+j}) ≤ W = u_W(0)/(1 − β)`. -/
theorem gr_sum_le_W (E : TGEnv) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {t e : ℕ → ℝ}
    (h : gr_Adm E t e) (n : ℕ) : gr_vL E β t e n + gr_vS E β t e n ≤ tg_W E β := by
  obtain ⟨M, hM⟩ := gr_bound E h
  have hsL := gr_summable hβ0 hβ1 (fun j => (hM (n + j)).1)
  have hsS := gr_summable hβ0 hβ1 (fun j => (hM (n + j)).2.1)
  unfold gr_vL gr_vS
  rw [← hsL.tsum_add hsS]
  have hW : tg_W E β = ∑' j : ℕ, β ^ j * (E.uS 0 + E.uL 0) := by
    rw [gr_tsum_const hβ0 hβ1]
    rfl
  rw [hW]
  refine (hsL.add hsS).tsum_le_tsum (fun j => ?_)
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right _)
  have hle := E.uW_antitoneOn ⟨le_rfl, E.tN_pos.le.trans E.tN_le⟩ (h.1 (n + j)) (h.1 (n + j)).1
  unfold tg_rL tg_rS
  have : β ^ j * (E.uL (t (n + j)) + e (n + j)) + β ^ j * (E.uS (t (n + j)) - e (n + j)) =
      β ^ j * (E.uS (t (n + j)) + E.uL (t (n + j))) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hle (pow_nonneg hβ0 j)

/-- `W = u_W(0) + βW`. -/
theorem gr_W_rec (E : TGEnv) {β : ℝ} (hβ1 : β < 1) :
    tg_W E β = E.uS 0 + E.uL 0 + β * tg_W E β := by
  unfold tg_W
  have h1 : (1 - β) ≠ 0 := by
    intro h
    linarith
  field_simp
  ring

/-- `v^N_L = u_L(t^N) + βv^N_L`. -/
theorem gr_vNL_rec (E : TGEnv) {β : ℝ} (hβ1 : β < 1) :
    tg_vNL E β = E.uL E.tN + β * tg_vNL E β := by
  unfold tg_vNL
  have h1 : (1 - β) ≠ 0 := by
    intro h
    linarith
  field_simp
  ring

/-- `v^N_S = u_S(t^N) + βv^N_S`. -/
theorem gr_vNS_rec (E : TGEnv) {β : ℝ} (hβ1 : β < 1) :
    tg_vNS E β = E.uS E.tN + β * tg_vNS E β := by
  unfold tg_vNS
  have h1 : (1 - β) ≠ 0 := by
    intro h
    linarith
  field_simp
  ring

/-- `β(W − v^N_S) = v**_L − u_L(0)`. -/
theorem gr_key (E : TGEnv) {β : ℝ} (hβ1 : β < 1) :
    β * (tg_W E β - tg_vNS E β) = tg_vss E β - E.uL 0 := by
  unfold tg_W tg_vNS tg_vss tg_DS
  have h1 : (1 - β) ≠ 0 := by
    intro h
    linarith
  field_simp
  ring

/-- `βv*_L = v^N_L − u_L(0)`. -/
theorem gr_vstar_mul (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) :
    β * tg_vstar E β = tg_vNL E β - E.uL 0 := by
  unfold tg_vstar
  field_simp

/-- The upper end of the domain of `P`, `v_max = v**_L + u_L(t^N) − u_L(0)`. -/
noncomputable def gr_vmax (E : TGEnv) (β : ℝ) : ℝ := tg_vss E β + tg_DL E

/-- The bound on `u_L(t_0)` implied by `S`'s participation constraint: `c(v) = v − β(W − v^N_S)`. -/
noncomputable def gr_c (E : TGEnv) (β v : ℝ) : ℝ := v - β * (tg_W E β - tg_vNS E β)

/-- `g(c)`: the largest world welfare `u_W(t)` over tariffs `t ∈ [0, τ]` with `u_L(t) ≥ c`. -/
noncomputable def gr_g (E : TGEnv) (c : ℝ) : ℝ :=
  sSup ((fun t => E.uS t + E.uL t) '' {t | t ∈ Icc 0 E.τ ∧ c ≤ E.uL t})

/-- The set defining `g(c)` is bounded above by `u_W(0)`. -/
theorem gr_g_bdd (E : TGEnv) (c : ℝ) :
    BddAbove ((fun t => E.uS t + E.uL t) '' {t | t ∈ Icc 0 E.τ ∧ c ≤ E.uL t}) := by
  refine ⟨E.uS 0 + E.uL 0, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact E.uW_antitoneOn ⟨le_rfl, E.tN_pos.le.trans E.tN_le⟩ ht.1 ht.1.1

/-- `u_W(t) ≤ g(c)` for every tariff with `u_L(t) ≥ c`. -/
theorem gr_le_g (E : TGEnv) {c t : ℝ} (ht : t ∈ Icc 0 E.τ) (hc : c ≤ E.uL t) :
    E.uS t + E.uL t ≤ gr_g E c :=
  le_csSup (gr_g_bdd E c) ⟨t, ⟨ht, hc⟩, rfl⟩

/-- For `c ≤ u_L(0)`, `g(c) = u_W(0)` (free trade is allowed). -/
theorem gr_g_of_le (E : TGEnv) {c : ℝ} (hc : c ≤ E.uL 0) : gr_g E c = E.uS 0 + E.uL 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 E.τ := ⟨le_rfl, E.tN_pos.le.trans E.tN_le⟩
  refine le_antisymm (csSup_le ⟨_, ⟨0, ⟨h0, hc⟩, rfl⟩⟩ ?_) (gr_le_g E h0 hc)
  rintro _ ⟨t, ht, rfl⟩
  exact E.uW_antitoneOn h0 ht.1 ht.1.1

/-- For `u_L(0) ≤ c ≤ u_L(t^N)` there is `t* ∈ [0, t^N]` with `u_L(t*) = c`. -/
theorem gr_tstar_exists (E : TGEnv) {c : ℝ} (hc : c ∈ Icc (E.uL 0) (E.uL E.tN)) :
    ∃ t ∈ Icc 0 E.tN, E.uL t = c :=
  intermediate_value_Icc E.tN_pos.le (E.uL_cont.mono (Icc_subset_Icc le_rfl E.tN_le)) hc

/-- If `t* ∈ [0, t^N]` and `u_L(t*) = c` then `g(c) = u_W(t*)`. -/
theorem gr_g_of_tstar (E : TGEnv) {c ts : ℝ} (hts : ts ∈ Icc 0 E.tN) (hc : E.uL ts = c) :
    gr_g E c = E.uS ts + E.uL ts := by
  have hts' : ts ∈ Icc 0 E.τ := ⟨hts.1, hts.2.trans E.tN_le⟩
  refine le_antisymm (csSup_le ⟨_, ⟨ts, ⟨hts', hc.ge⟩, rfl⟩⟩ ?_) (gr_le_g E hts' hc.ge)
  rintro _ ⟨t, ht, rfl⟩
  have hle : ts ≤ t := by
    by_cases htn : t ≤ E.tN
    · exact (E.uL_strictMonoOn.le_iff_le hts ⟨ht.1.1, htn⟩).1 (hc ▸ ht.2)
    · exact hts.2.trans (le_of_not_ge htn)
  exact E.uW_antitoneOn hts' ht.1 hle

/-- `g(c)` is attained for every `c ≤ u_L(t^N)`. -/
theorem gr_g_attained (E : TGEnv) {c : ℝ} (hc : c ≤ E.uL E.tN) :
    ∃ t ∈ Icc 0 E.τ, c ≤ E.uL t ∧ gr_g E c = E.uS t + E.uL t := by
  have h0 : (0 : ℝ) ∈ Icc 0 E.τ := ⟨le_rfl, E.tN_pos.le.trans E.tN_le⟩
  by_cases h : c ≤ E.uL 0
  · exact ⟨0, h0, h, gr_g_of_le E h⟩
  · obtain ⟨ts, hts, htc⟩ := gr_tstar_exists E ⟨(not_le.1 h).le, hc⟩
    exact ⟨ts, ⟨hts.1, hts.2.trans E.tN_le⟩, htc.ge, gr_g_of_tstar E hts htc⟩

/-- `g` is antitone: a tighter lower bound on `u_L` leaves fewer tariffs. -/
theorem gr_g_anti (E : TGEnv) {c c' : ℝ} (hcc : c ≤ c') (hc' : c' ≤ E.uL E.tN) :
    gr_g E c' ≤ gr_g E c := by
  obtain ⟨t, ht, htc, hg⟩ := gr_g_attained E hc'
  rw [hg]
  exact gr_le_g E ht (hcc.trans htc)

/-- `g` is concave on `c ≤ u_L(t^N)`, because `u_L` and `u_W` are concave: mixing two
tariffs keeps `u_L` above the mixed bound and `u_W` above the mixed welfare. -/
theorem gr_g_concave (E : TGEnv) : ConcaveOn ℝ (Iic (E.uL E.tN)) (gr_g E) := by
  refine ⟨convex_Iic _, fun c1 hc1 c2 hc2 a b ha hb hab => ?_⟩
  obtain ⟨t1, ht1, htc1, hg1⟩ := gr_g_attained E hc1
  obtain ⟨t2, ht2, htc2, hg2⟩ := gr_g_attained E hc2
  have hmix : a • t1 + b • t2 ∈ Icc 0 E.τ := (convex_Icc 0 E.τ) ht1 ht2 ha hb hab
  have hL := E.uL_concave.2 ht1 ht2 ha hb hab
  have hW := E.uW_concave.2 ht1 ht2 ha hb hab
  simp only [smul_eq_mul] at hL hW hmix ⊢
  rw [hg1, hg2]
  have hc : a * c1 + b * c2 ≤ E.uL (a * t1 + b * t2) := by
    have := add_le_add (mul_le_mul_of_nonneg_left htc1 ha) (mul_le_mul_of_nonneg_left htc2 hb)
    linarith
  exact hW.trans (gr_le_g E hmix hc)

/-- The upper bound from any sustainable policy: with `v = v_{L,0}`,
`v_{S,0} ≤ βW − v + u_W(t_0)` and `u_L(t_0) ≥ c(v)`. -/
theorem gr_upper (E : TGEnv) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {t e : ℕ → ℝ}
    (h : gr_Sust E β t e) :
    gr_vS E β t e 0 ≤ β * tg_W E β - gr_vL E β t e 0 + (E.uS (t 0) + E.uL (t 0)) ∧
      gr_c E β (gr_vL E β t e 0) ≤ E.uL (t 0) := by
  have hL := gr_vL_rec E hβ0 hβ1 h.1 0
  have hS := gr_vS_rec E hβ0 hβ1 h.1 0
  have hW := gr_sum_le_W E hβ0 hβ1 h.1 1
  have hPC := (h.2 0).2
  unfold tg_rL at hL
  unfold tg_rS at hS
  unfold gr_c
  constructor
  · nlinarith
  · nlinarith

/-- LS, (26.3.29), p. 1105: every sustainable policy gives `L` at least its Nash value,
`v_{L,0} ≥ v^N_L`. -/
theorem gr_vL_ge_vN (E : TGEnv) {β : ℝ} (hβ1 : β < 1) {t e : ℕ → ℝ} (h : gr_Sust E β t e) :
    tg_vNL E β ≤ gr_vL E β t e 0 := by
  have := (h.2 0).1
  have h0 := h.1.2.1 0
  rw [gr_vNL_rec E hβ1]
  linarith

/-- No sustainable policy gives `L` more than `v_max = v**_L + u_L(t^N) − u_L(0)`. -/
theorem gr_vL_le_vmax (E : TGEnv) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {t e : ℕ → ℝ}
    (h : gr_Sust E β t e) : gr_vL E β t e 0 ≤ gr_vmax E β := by
  have h1 := (gr_upper E hβ0 hβ1 h).2
  have h2 := E.uL_le (t 0) (h.1.1 0)
  unfold gr_c at h1
  rw [gr_key E hβ1] at h1
  unfold gr_vmax tg_DL
  linarith

/-- The policy that plays `x` at date `0` and then follows `f`. -/
def gr_cons (x : ℝ) (f : ℕ → ℝ) : ℕ → ℝ := fun n => Nat.casesOn n x f

/-- Continuation values of `gr_cons` from date `n + 1` are those of the tail from date `n`. -/
theorem gr_vL_cons (E : TGEnv) (β : ℝ) (x y : ℝ) (t e : ℕ → ℝ) (n : ℕ) :
    gr_vL E β (gr_cons x t) (gr_cons y e) (n + 1) = gr_vL E β t e n := by
  unfold gr_vL
  have : ∀ j, n + 1 + j = (n + j) + 1 := by
    intro j
    omega
  simp only [this]
  rfl

/-- Continuation values of `gr_cons` from date `n + 1` are those of the tail from date `n`. -/
theorem gr_vS_cons (E : TGEnv) (β : ℝ) (x y : ℝ) (t e : ℕ → ℝ) (n : ℕ) :
    gr_vS E β (gr_cons x t) (gr_cons y e) (n + 1) = gr_vS E β t e n := by
  unfold gr_vS
  have : ∀ j, n + 1 + j = (n + j) + 1 := by
    intro j
    omega
  simp only [this]
  rfl

/-- Prepending a first period `(t₀, e₀)` to a sustainable policy with values `(y, z)` gives a
sustainable policy with values `(u_L(t₀) + e₀ + βy, u_S(t₀) − e₀ + βz)`, provided the date-0
participation constraints `y ≥ β⁻¹(u_L(t^N) + βv^N_L − u_L(t₀))` and `e₀ ≤ β(z − v^N_S)` hold. -/
theorem gr_cons_sust (E : TGEnv) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {t e : ℕ → ℝ}
    (h : gr_Sust E β t e) {t0 e0 : ℝ} (ht0 : t0 ∈ Icc 0 E.τ) (he0 : 0 ≤ e0)
    (hL : E.uL E.tN + β * tg_vNL E β ≤ E.uL t0 + β * gr_vL E β t e 0)
    (hS : e0 ≤ β * (gr_vS E β t e 0 - tg_vNS E β)) :
    gr_Sust E β (gr_cons t0 t) (gr_cons e0 e) ∧
      gr_vL E β (gr_cons t0 t) (gr_cons e0 e) 0 = E.uL t0 + e0 + β * gr_vL E β t e 0 ∧
      gr_vS E β (gr_cons t0 t) (gr_cons e0 e) 0 = E.uS t0 - e0 + β * gr_vS E β t e 0 := by
  obtain ⟨K, hK⟩ := h.1.2.2
  have hadm : gr_Adm E (gr_cons t0 t) (gr_cons e0 e) := by
    refine ⟨fun n => ?_, fun n => ?_, ⟨max e0 K, fun n => ?_⟩⟩
    · cases n with
      | zero => exact ht0
      | succ n => exact h.1.1 n
    · cases n with
      | zero => exact he0
      | succ n => exact h.1.2.1 n
    · cases n with
      | zero => exact le_max_left _ _
      | succ n => exact (hK n).trans (le_max_right _ _)
  have hvL0 : gr_vL E β (gr_cons t0 t) (gr_cons e0 e) 0 = E.uL t0 + e0 + β * gr_vL E β t e 0 := by
    rw [gr_vL_rec E hβ0 hβ1 hadm 0, gr_vL_cons]
    rfl
  have hvS0 : gr_vS E β (gr_cons t0 t) (gr_cons e0 e) 0 = E.uS t0 - e0 + β * gr_vS E β t e 0 := by
    rw [gr_vS_rec E hβ0 hβ1 hadm 0, gr_vS_cons]
    rfl
  refine ⟨⟨hadm, fun n => ?_⟩, hvL0, hvS0⟩
  cases n with
  | zero =>
    rw [hvL0, hvS0]
    change E.uL E.tN + e0 + β * tg_vNL E β ≤ _ ∧ E.uS t0 + β * tg_vNS E β ≤ _
    constructor <;> linarith
  | succ n =>
    rw [gr_vL_cons, gr_vS_cons]
    exact h.2 n

/-- The constant free-trade policy `(0, c)`. Its values are `(u_L(0) + c)/(1 − β)` and
`(u_S(0) − c)/(1 − β)`, and it is sustainable when `e_min ≤ c ≤ e_max` (Proposition 2). -/
theorem gr_stat_sust (E : TGEnv) {β c : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlo : tg_emin E β ≤ c) (hhi : c ≤ tg_emax E β) :
    gr_Sust E β (fun _ => 0) (fun _ => c) ∧
      (∀ n, gr_vL E β (fun _ => 0) (fun _ => c) n = (E.uL 0 + c) / (1 - β)) ∧
      ∀ n, gr_vS E β (fun _ => 0) (fun _ => c) n = (E.uS 0 - c) / (1 - β) := by
  have hc0 : 0 ≤ c := (div_pos (tg_DL_pos E) hβ0).le.trans hlo
  have hvL : ∀ n, gr_vL E β (fun _ => 0) (fun _ => c) n = (E.uL 0 + c) / (1 - β) := by
    intro n
    exact gr_tsum_const hβ0.le hβ1 _
  have hvS : ∀ n, gr_vS E β (fun _ => 0) (fun _ => c) n = (E.uS 0 - c) / (1 - β) := by
    intro n
    exact gr_tsum_const hβ0.le hβ1 _
  refine ⟨⟨⟨fun _ => ⟨le_rfl, E.tN_pos.le.trans E.tN_le⟩, fun _ => hc0, ⟨c, fun _ => le_rfl⟩⟩,
    fun n => ?_⟩, hvL, hvS⟩
  rw [hvL, hvS]
  have hL := (eq_26_3_17 E hβ0 hβ1).2 hlo
  have hS := (eq_26_3_19 E (e := c) hβ1).2 hhi
  exact ⟨hL, hS⟩

/-- `v^N_L ≤ v*_L ≤ v**_L` under the standing assumption. -/
theorem gr_chain (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβc : tg_vstar E β ≤ tg_vss E β) : tg_vNL E β ≤ tg_vstar E β ∧ tg_vstar E β ≤ tg_vss E β :=
  ⟨(eq_26_3_25 E hβ0 hβ1).2.2.le, hβc⟩

/-- `e_min ≤ e_max` under the standing assumption. -/
theorem gr_emin_le_emax (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβc : tg_vstar E β ≤ tg_vss E β) : tg_emin E β ≤ tg_emax E β := by
  rw [← eq_26_3_21 E hβ0 hβ1, ← eq_26_3_22] at hβc
  have h1 : 0 < 1 - β := by linarith
  rw [div_le_div_iff_of_pos_right h1] at hβc
  linarith

/-- LS, (26.3.39), p. 1113 (and §26.3.9, regions I and III): for `v ∈ [v^N_L, v**_L]` and any
continuation value `y ∈ [v*_L, v**_L]` with `e₀ = v − u_L(0) − βy ≥ 0`, free trade with
the transfer `e₀` today and the constant transfer `(1 − β)y − u_L(0)` from tomorrow on is
sustainable and puts `(v, W − v)` on the unconstrained frontier. -/
theorem gr_frontier_policy (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {v y : ℝ}
    (hv : v ∈ Icc (tg_vNL E β) (tg_vss E β)) (hy : y ∈ Icc (tg_vstar E β) (tg_vss E β))
    (he0 : 0 ≤ v - E.uL 0 - β * y) :
    gr_Sust E β (gr_cons 0 (fun _ => 0)) (gr_cons (v - E.uL 0 - β * y)
        (fun _ => (1 - β) * y - E.uL 0)) ∧
      gr_vL E β (gr_cons 0 (fun _ => 0)) (gr_cons (v - E.uL 0 - β * y)
        (fun _ => (1 - β) * y - E.uL 0)) 0 = v ∧
      gr_vS E β (gr_cons 0 (fun _ => 0)) (gr_cons (v - E.uL 0 - β * y)
        (fun _ => (1 - β) * y - E.uL 0)) 0 = tg_W E β - v := by
  have h1 : 0 < 1 - β := by linarith
  have h1' : (1 - β) ≠ 0 := h1.ne'
  have hmono : ∀ x z : ℝ, (E.uL 0 + x) / (1 - β) ≤ (E.uL 0 + z) / (1 - β) ↔ x ≤ z := by
    intro x z
    rw [div_le_div_iff_of_pos_right h1]
    constructor <;> intro h <;> linarith
  have hyval : (E.uL 0 + ((1 - β) * y - E.uL 0)) / (1 - β) = y := by
    field_simp
    ring
  have hlo : tg_emin E β ≤ (1 - β) * y - E.uL 0 := by
    rw [← hmono, eq_26_3_21 E hβ0 hβ1, hyval]
    exact hy.1
  have hhi : (1 - β) * y - E.uL 0 ≤ tg_emax E β := by
    rw [← hmono, eq_26_3_22, hyval]
    exact hy.2
  obtain ⟨hst, hvL, hvS⟩ := gr_stat_sust E hβ0 hβ1 hlo hhi
  have hvL0 : gr_vL E β (fun _ => 0) (fun _ => (1 - β) * y - E.uL 0) 0 = y := by
    rw [hvL, hyval]
  have hvS0 : gr_vS E β (fun _ => 0) (fun _ => (1 - β) * y - E.uL 0) 0 = tg_W E β - y := by
    rw [hvS, eq_26_3_24, hyval]
  have hstar := (eq_26_3_25 E hβ0 hβ1).2.1
  have hk := gr_key E hβ1
  have hWr := gr_W_rec E hβ1
  have hNL := gr_vNL_rec E hβ1
  obtain ⟨hs, hv0, hs0⟩ := gr_cons_sust E hβ0.le hβ1 hst (t0 := 0) ⟨le_rfl,
    E.tN_pos.le.trans E.tN_le⟩ he0 (by
      rw [hvL0]
      have : tg_vstar E β ≤ y := hy.1
      have hb : β * tg_vstar E β ≤ β * y := mul_le_mul_of_nonneg_left this hβ0.le
      rw [gr_vstar_mul E hβ0] at hb
      linarith) (by
      rw [hvS0]
      have : β * (tg_W E β - y - tg_vNS E β) = tg_vss E β - E.uL 0 - β * y := by
        rw [← hk]
        ring
      rw [this]
      linarith [hv.2])
  refine ⟨hs, ?_, ?_⟩
  · rw [hv0, hvL0]
    ring
  · rw [hs0, hvS0]
    linarith

/-- LS, §26.3.9, regions I and III: every `v ∈ [v^N_L, v**_L]` is attained on the unconstrained
frontier by a sustainable free-trade policy. -/
theorem gr_frontier_exists (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβc : tg_vstar E β ≤ tg_vss E β) {v : ℝ} (hv : v ∈ Icc (tg_vNL E β) (tg_vss E β)) :
    ∃ t e, gr_Sust E β t e ∧ gr_vL E β t e 0 = v ∧ gr_vS E β t e 0 = tg_W E β - v := by
  have hy : max v (tg_vstar E β) ∈ Icc (tg_vstar E β) (tg_vss E β) :=
    ⟨le_max_right _ _, max_le hv.2 hβc⟩
  have he0 : 0 ≤ v - E.uL 0 - β * max v (tg_vstar E β) := by
    rcases le_total v (tg_vstar E β) with h | h
    · rw [max_eq_right h, gr_vstar_mul E hβ0]
      linarith [hv.1]
    · rw [max_eq_left h]
      have h2 : β * tg_vstar E β ≤ β * v := mul_le_mul_of_nonneg_left h hβ0.le
      rw [gr_vstar_mul E hβ0] at h2
      have := (eq_26_3_25 E hβ0 hβ1).2.2
      have h3 := gr_vNL_rec E hβ1
      have hD := tg_DL_pos E
      unfold tg_DL at hD
      nlinarith
  exact ⟨_, _, gr_frontier_policy E hβ0 hβ1 hv hy he0⟩

/-- LS, (26.3.35), p. 1107, attained: for `v ∈ (v**_L, v_max]`, the tariff `t*` with
`u_L(t*) = c(v)` today and free trade at `v**_L` from tomorrow on is sustainable, gives `L` the
value `v`, and gives `S` the value `u_S(t*) + βv^N_S`. -/
theorem gr_regionII_policy (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβc : tg_vstar E β ≤ tg_vss E β) {v ts : ℝ} (hts : ts ∈ Icc 0 E.tN)
    (hc : E.uL ts = gr_c E β v) (hv : tg_vss E β ≤ v) :
    ∃ t e, gr_Sust E β t e ∧ gr_vL E β t e 0 = v ∧
      gr_vS E β t e 0 = E.uS ts + β * tg_vNS E β := by
  obtain ⟨q, f, hq, hqL, hqS⟩ := gr_frontier_exists E hβ0 hβ1 hβc
    ⟨(gr_chain E hβ0 hβ1 hβc).1.trans hβc, le_rfl⟩
  have hk := gr_key E hβ1
  have hNL := gr_vNL_rec E hβ1
  have hm := gr_vstar_mul E hβ0
  have hts' : ts ∈ Icc 0 E.τ := ⟨hts.1, hts.2.trans E.tN_le⟩
  have hL0 : E.uL 0 ≤ E.uL ts := E.uL_strictMonoOn.monotoneOn ⟨le_rfl, E.tN_pos.le⟩ hts hts.1
  unfold gr_c at hc
  have he0 : 0 ≤ tg_vss E β - E.uL 0 - β * tg_vss E β := by
    have := eq_26_3_22 E β
    have h1 : 0 < 1 - β := by linarith
    have h2 : tg_vss E β - E.uL 0 - β * tg_vss E β = tg_emax E β := by
      rw [← this]
      field_simp
      ring
    rw [h2]
    exact mul_nonneg hβ0.le ((tg_DL_pos E).trans (tg_DL_lt_DS E)).le
  obtain ⟨hs, hv0, hs0⟩ := gr_cons_sust E hβ0.le hβ1 hq hts' he0 (by
      rw [hqL]
      have : β * tg_vstar E β ≤ β * tg_vss E β := mul_le_mul_of_nonneg_left hβc hβ0.le
      linarith) (by
      rw [hqS]
      have : β * (tg_W E β - tg_vss E β - tg_vNS E β) =
          tg_vss E β - E.uL 0 - β * tg_vss E β := by
        rw [← hk]
        ring
      rw [this])
  refine ⟨_, _, hs, ?_, ?_⟩
  · rw [hv0, hqL]
    linarith
  · rw [hs0, hqS]
    have : β * (tg_W E β - tg_vss E β) =
        β * tg_vNS E β + (tg_vss E β - E.uL 0 - β * tg_vss E β) := by
      rw [← hk]
      ring
    linarith

/-- The value `S` gets is `βW − v + g(c(v))` at best, and this is attained, for every
`v ∈ [v^N_L, v_max]` (LS, §26.3.8–§26.3.9). -/
theorem gr_P_isGreatest (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβc : tg_vstar E β ≤ tg_vss E β) {v : ℝ} (hv : v ∈ Icc (tg_vNL E β) (gr_vmax E β)) :
    IsGreatest {x | ∃ t e, gr_Sust E β t e ∧ gr_vL E β t e 0 = v ∧ gr_vS E β t e 0 = x}
      (β * tg_W E β - v + gr_g E (gr_c E β v)) := by
  constructor
  · by_cases h : v ≤ tg_vss E β
    · obtain ⟨t, e, hs, hL, hS⟩ := gr_frontier_exists E hβ0 hβ1 hβc ⟨hv.1, h⟩
      refine ⟨t, e, hs, hL, ?_⟩
      have hc : gr_c E β v ≤ E.uL 0 := by
        unfold gr_c
        rw [gr_key E hβ1]
        linarith
      rw [hS, gr_g_of_le E hc]
      linarith [gr_W_rec E hβ1]
    · have hc : gr_c E β v ∈ Icc (E.uL 0) (E.uL E.tN) := by
        unfold gr_c
        rw [gr_key E hβ1]
        have := hv.2
        unfold gr_vmax tg_DL at this
        constructor <;> linarith
      obtain ⟨ts, hts, htc⟩ := gr_tstar_exists E hc
      obtain ⟨t, e, hs, hL, hS⟩ := gr_regionII_policy E hβ0 hβ1 hβc hts htc (not_le.1 h).le
      refine ⟨t, e, hs, hL, ?_⟩
      rw [hS, gr_g_of_tstar E hts htc, htc]
      unfold gr_c
      ring
  · rintro x ⟨t, e, hs, hL, rfl⟩
    have hu := gr_upper E hβ0.le hβ1 hs
    rw [hL] at hu
    exact hu.1.trans (by linarith [gr_le_g E (hs.1.1 0) hu.2])

/-- LS, (26.3.26), p. 1104: the closed form `P(v) = βW − v + g(c(v))` on `[v^N_L, v_max]`. -/
theorem gr_P_eq (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβc : tg_vstar E β ≤ tg_vss E β) {v : ℝ} (hv : v ∈ Icc (tg_vNL E β) (gr_vmax E β)) :
    gr_P E β v = β * tg_W E β - v + gr_g E (gr_c E β v) :=
  (gr_P_isGreatest E hβ0 hβ1 hβc hv).csSup_eq

/-- LS, §26.3.9, regions I and III (26.3.29)–(26.3.30), (26.3.36a): `P(v) = W − v` on
`[v^N_L, v**_L]`: the constrained frontier coincides with the unconstrained one. -/
theorem gr_P_frontier (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβc : tg_vstar E β ≤ tg_vss E β) {v : ℝ} (hv : v ∈ Icc (tg_vNL E β) (tg_vss E β)) :
    gr_P E β v = tg_W E β - v := by
  have hv' : v ∈ Icc (tg_vNL E β) (gr_vmax E β) :=
    ⟨hv.1, hv.2.trans (by unfold gr_vmax; linarith [tg_DL_pos E])⟩
  have hc : gr_c E β v ≤ E.uL 0 := by
    unfold gr_c
    rw [gr_key E hβ1]
    linarith [hv.2]
  rw [gr_P_eq E hβ0 hβ1 hβc hv', gr_g_of_le E hc]
  linarith [gr_W_rec E hβ1]

/-- LS, §26.3.9, region II (26.3.32)–(26.3.35): for `v ∈ (v**_L, v_max]` there is `t* ∈ (0, t^N]`
with `u_L(t*) = u_L(0) + v − v**_L`; `P(v) = u_S(t*) + βv^N_S < W − v`, so the pair is strictly
inside the unconstrained frontier; and `t* < t^N` when `v < v_max`. -/
theorem gr_P_regionII (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβc : tg_vstar E β ≤ tg_vss E β) {v : ℝ} (hv : v ∈ Ioc (tg_vss E β) (gr_vmax E β)) :
    ∃ ts ∈ Ioc 0 E.tN, E.uL ts = E.uL 0 + v - tg_vss E β ∧
      gr_P E β v = E.uS ts + β * tg_vNS E β ∧ gr_P E β v < tg_W E β - v ∧
      (v < gr_vmax E β → ts < E.tN) := by
  have hk := gr_key E hβ1
  have hc : gr_c E β v ∈ Icc (E.uL 0) (E.uL E.tN) := by
    unfold gr_c
    rw [hk]
    have := hv.2
    unfold gr_vmax tg_DL at this
    constructor <;> linarith [hv.1]
  obtain ⟨ts, hts, htc⟩ := gr_tstar_exists E hc
  have hcv : gr_c E β v = E.uL 0 + v - tg_vss E β := by
    unfold gr_c
    rw [hk]
    ring
  have hts0 : 0 < ts := by
    rcases eq_or_lt_of_le hts.1 with h | h
    · rw [← h, hcv] at htc
      linarith [hv.1]
    · exact h
  have hv' : v ∈ Icc (tg_vNL E β) (gr_vmax E β) :=
    ⟨((gr_chain E hβ0 hβ1 hβc).1.trans hβc).trans hv.1.le, hv.2⟩
  have hP : gr_P E β v = E.uS ts + β * tg_vNS E β := by
    rw [gr_P_eq E hβ0 hβ1 hβc hv', gr_g_of_tstar E hts htc, htc]
    unfold gr_c
    ring
  refine ⟨ts, ⟨hts0, hts.2⟩, htc.trans hcv, hP, ?_, fun hlt => ?_⟩
  · rw [gr_P_eq E hβ0 hβ1 hβc hv', gr_g_of_tstar E hts htc]
    have := E.uW_lt ts ⟨hts0, hts.2.trans E.tN_le⟩
    linarith [gr_W_rec E hβ1]
  · rcases eq_or_lt_of_le hts.2 with h | h
    · rw [h, hcv] at htc
      unfold gr_vmax tg_DL at hlt
      linarith
    · exact h

/-- LS, (26.3.31), p. 1106: `P(v**_L) = W − v**_L = u_S(0) + βu_S(t^N)/(1 − β) > v^N_S`. -/
theorem eq_26_3_31 (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβc : tg_vstar E β ≤ tg_vss E β) :
    gr_P E β (tg_vss E β) = tg_W E β - tg_vss E β ∧
      tg_W E β - tg_vss E β = E.uS 0 + β * (E.uS E.tN / (1 - β)) ∧
      tg_vNS E β < gr_P E β (tg_vss E β) := by
  have h1 : (1 - β) ≠ 0 := by
    intro h
    linarith
  have hP := gr_P_frontier E hβ0 hβ1 hβc ⟨(gr_chain E hβ0 hβ1 hβc).1.trans hβc, le_rfl⟩
  have hW : tg_W E β - tg_vss E β = E.uS 0 + β * (E.uS E.tN / (1 - β)) := by
    unfold tg_W tg_vss tg_DS
    field_simp
    ring
  refine ⟨hP, hW, ?_⟩
  rw [hP, hW, gr_vNS_rec E hβ1]
  unfold tg_vNS
  have := (tg_DL_pos E).trans (tg_DL_lt_DS E)
  unfold tg_DS at this
  linarith

/-- LS, p. 1105: `P` is concave on its domain `[v^N_L, v_max]`. -/
theorem gr_P_concave (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβc : tg_vstar E β ≤ tg_vss E β) :
    ConcaveOn ℝ (Icc (tg_vNL E β) (gr_vmax E β)) (gr_P E β) := by
  refine ⟨convex_Icc _ _, fun v1 hv1 v2 hv2 a b ha hb hab => ?_⟩
  have hmix : a • v1 + b • v2 ∈ Icc (tg_vNL E β) (gr_vmax E β) :=
    (convex_Icc _ _) hv1 hv2 ha hb hab
  simp only [smul_eq_mul] at hmix ⊢
  rw [gr_P_eq E hβ0 hβ1 hβc hv1, gr_P_eq E hβ0 hβ1 hβc hv2, gr_P_eq E hβ0 hβ1 hβc hmix]
  have hdom : ∀ v ∈ Icc (tg_vNL E β) (gr_vmax E β), gr_c E β v ∈ Iic (E.uL E.tN) := by
    intro v hv
    unfold gr_c
    rw [gr_key E hβ1]
    have := hv.2
    unfold gr_vmax tg_DL at this
    simp only [mem_Iic]
    linarith
  have hg := (gr_g_concave E).2 (hdom v1 hv1) (hdom v2 hv2) ha hb hab
  simp only [smul_eq_mul] at hg
  have hcmix : gr_c E β (a * v1 + b * v2) = a * gr_c E β v1 + b * gr_c E β v2 := by
    unfold gr_c
    have : b = 1 - a := by linarith
    subst this
    ring
  rw [hcmix]
  have : b = 1 - a := by linarith
  subst this
  nlinarith

/-- `P` is strictly decreasing on its domain. -/
theorem gr_P_strictAnti (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβc : tg_vstar E β ≤ tg_vss E β) :
    StrictAntiOn (gr_P E β) (Icc (tg_vNL E β) (gr_vmax E β)) := by
  intro v hv v' hv' hlt
  rw [gr_P_eq E hβ0 hβ1 hβc hv, gr_P_eq E hβ0 hβ1 hβc hv']
  have hc' : gr_c E β v' ≤ E.uL E.tN := by
    unfold gr_c
    rw [gr_key E hβ1]
    have := hv'.2
    unfold gr_vmax tg_DL at this
    linarith
  have := gr_g_anti E (c := gr_c E β v) (by unfold gr_c; linarith) hc'
  linarith

/-- LS, (26.3.26)–(26.3.27), p. 1104: `P` satisfies its functional equation
`P(v) = max {u_S(t) − e + βP(y)}` over `t ∈ [0, τ]`, `e ≥ 0`, `y ∈ [v^N_L, v_max]` subject to
promise keeping (26.3.27a) `u_L(t) + e + βy ≥ v` and the participation constraints (26.3.27b)
and (26.3.27c); the maximum is attained. -/
theorem eq_26_3_26 (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβc : tg_vstar E β ≤ tg_vss E β) {v : ℝ} (hv : v ∈ Icc (tg_vNL E β) (gr_vmax E β)) :
    IsGreatest {x | ∃ t e y, t ∈ Icc 0 E.τ ∧ 0 ≤ e ∧ y ∈ Icc (tg_vNL E β) (gr_vmax E β) ∧
      v ≤ E.uL t + e + β * y ∧ E.uL E.tN + e + β * tg_vNL E β ≤ E.uL t + e + β * y ∧
      E.uS t + β * tg_vNS E β ≤ E.uS t - e + β * gr_P E β y ∧ x = E.uS t - e + β * gr_P E β y}
      (gr_P E β v) := by
  constructor
  · -- the date-0 action and date-1 continuation of an optimal policy
    obtain ⟨⟨t, e, hs, hL, hS⟩, _⟩ := gr_P_isGreatest E hβ0 hβ1 hβc hv
    have hPv : gr_P E β v = gr_vS E β t e 0 := by
      rw [hS]
      exact gr_P_eq E hβ0 hβ1 hβc hv
    have hrL := gr_vL_rec E hβ0.le hβ1 hs.1 0
    have hrS := gr_vS_rec E hβ0.le hβ1 hs.1 0
    unfold tg_rL at hrL
    unfold tg_rS at hrS
    have hs1 : gr_Sust E β (fun n => t (n + 1)) (fun n => e (n + 1)) := by
      obtain ⟨K, hK⟩ := hs.1.2.2
      refine ⟨⟨fun n => hs.1.1 _, fun n => hs.1.2.1 _, ⟨K, fun n => hK _⟩⟩, fun n => ?_⟩
      have h2 := hs.2 (n + 1)
      have hL' : gr_vL E β (fun n => t (n + 1)) (fun n => e (n + 1)) n = gr_vL E β t e (n + 1) := by
        unfold gr_vL
        have : ∀ j, n + j + 1 = n + 1 + j := by
          intro j
          omega
        simp only [this]
      have hS' : gr_vS E β (fun n => t (n + 1)) (fun n => e (n + 1)) n = gr_vS E β t e (n + 1) := by
        unfold gr_vS
        have : ∀ j, n + j + 1 = n + 1 + j := by
          intro j
          omega
        simp only [this]
      rw [hL', hS']
      exact h2
    have hL1 : gr_vL E β (fun n => t (n + 1)) (fun n => e (n + 1)) 0 = gr_vL E β t e 1 := by
      unfold gr_vL
      simp only [zero_add]
      have : ∀ j, j + 1 = 1 + j := by
        intro j
        omega
      simp only [this]
    have hS1 : gr_vS E β (fun n => t (n + 1)) (fun n => e (n + 1)) 0 = gr_vS E β t e 1 := by
      unfold gr_vS
      simp only [zero_add]
      have : ∀ j, j + 1 = 1 + j := by
        intro j
        omega
      simp only [this]
    have hy : gr_vL E β t e 1 ∈ Icc (tg_vNL E β) (gr_vmax E β) := by
      rw [← hL1]
      exact ⟨gr_vL_ge_vN E hβ1 hs1, gr_vL_le_vmax E hβ0.le hβ1 hs1⟩
    have hPy : gr_vS E β t e 1 ≤ gr_P E β (gr_vL E β t e 1) := by
      rw [← hS1, ← hL1]
      exact le_csSup ⟨_, (gr_P_isGreatest E hβ0 hβ1 hβc (hL1 ▸ hy)).2⟩ ⟨_, _, hs1, rfl, rfl⟩
    have hPC := hs.2 0
    simp only [zero_add] at hrL hrS
    have hbP := mul_le_mul_of_nonneg_left hPy hβ0.le
    refine ⟨t 0, e 0, gr_vL E β t e 1, hs.1.1 0, hs.1.2.1 0, hy, ?_, ?_, ?_, ?_⟩
    · rw [← hrL, hL]
    · rw [← hrL]
      exact hPC.1
    · linarith [hPC.2]
    · apply le_antisymm
      · rw [hPv, hrS]
        linarith
      · -- `S`'s value is the largest over sustainable policies with `L`'s value `v`
        obtain ⟨q, f, hq, hqL, hqS⟩ := (gr_P_isGreatest E hβ0 hβ1 hβc hy).1
        rw [← gr_P_eq E hβ0 hβ1 hβc hy] at hqS
        have hc := gr_cons_sust E hβ0.le hβ1 hq (hs.1.1 0) (hs.1.2.1 0)
          (by rw [hqL]; linarith [hPC.1]) (by rw [hqS]; linarith [hPC.2])
        have hv2 : gr_vL E β (gr_cons (t 0) q) (gr_cons (e 0) f) 0 = v := by
          rw [hc.2.1, hqL, ← hL, hrL]
        have hle : gr_vS E β (gr_cons (t 0) q) (gr_cons (e 0) f) 0 ≤ gr_P E β v :=
          le_csSup ⟨_, (gr_P_isGreatest E hβ0 hβ1 hβc hv).2⟩ ⟨_, _, hc.1, hv2, rfl⟩
        rw [hc.2.2, hqS] at hle
        exact hle
  · rintro x ⟨t, e, y, ht, he, hy, hpk, hPCL, hPCS, rfl⟩
    obtain ⟨q, f, hq, hqL, hqS⟩ := (gr_P_isGreatest E hβ0 hβ1 hβc hy).1
    rw [← gr_P_eq E hβ0 hβ1 hβc hy] at hqS
    have hc := gr_cons_sust E hβ0.le hβ1 hq ht he (by rw [hqL]; linarith) (by
      rw [hqS]
      nlinarith)
    set v' := E.uL t + e + β * y with hv'
    have hv'dom : v' ∈ Icc (tg_vNL E β) (gr_vmax E β) := by
      have h1 := gr_vL_ge_vN E hβ1 hc.1
      have h2 := gr_vL_le_vmax E hβ0.le hβ1 hc.1
      rw [hc.2.1, hqL] at h1 h2
      exact ⟨h1, h2⟩
    have hle : gr_vS E β (gr_cons t q) (gr_cons e f) 0 ≤ gr_P E β v' := by
      exact le_csSup ⟨_, (gr_P_isGreatest E hβ0 hβ1 hβc hv'dom).2⟩
        ⟨_, _, hc.1, by rw [hc.2.1, hqL], rfl⟩
    rw [hc.2.2, hqS] at hle
    rcases eq_or_lt_of_le hpk with h | h
    · rw [h]
      exact hle
    · exact hle.trans (gr_P_strictAnti E hβ0 hβ1 hβc hv hv'dom h).le

/-- LS, p. 1105 (departure 2): the Bond–Park `u_S` is not concave on admissible tariffs: with
`ȳ = 0`, `u_S(0.9) + u_S(0.5) > 2u_S(0.7)` (`u_S'' = −4(1 − 2t)/(2 − t)⁴ > 0` for `t > 1/2`),
so the objective `u_S(t) − e + βP(y)` of (26.3.26) is not jointly concave. -/
theorem gr_uS_not_concave : ¬ ConcaveOn ℝ (Icc 0 (9 / 10)) (tm_uS 0) := by
  intro h
  have hc := h.2 (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 (9 / 10))
    (⟨by norm_num, by norm_num⟩ : (9 / 10 : ℝ) ∈ Icc 0 (9 / 10))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [tm_uS_eq 0 (by norm_num), tm_uS_eq 0 (by norm_num), tm_uS_eq 0 (by norm_num)] at hc
  norm_num at hc

end LS.InternationalTrade
