/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSMatchingMechanics.FundamentalSurplus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Overlapping generations in one matching function: the market economy

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §30.4.1-30.4.3,
pp. 1291-1297 (after Chéron, Hairault and Langot).

Workers live `T` periods in the labour market, all in one matching function with job-finding
probability `f = θq(θ)`. Productivity is redrawn every period from a distribution `G`;
`Φ(R) = ∫_R^1 [1 − G(ε)] dε` (`olgPhi`). We index reservation productivities by the time to
retirement `n = T − i`: `R_T = b`, `R_{i} = b − kΦ(R_{i+1})` (`olgRes`); the market has `b = z`,
`k = β(1 − θqφ)`.

* (30.4.1): the unemployment rates stay in `[0, 1]` (`olgUnemp`, `eq_30_4_1`).
* (30.4.5)-(30.4.6), (30.4.9): the two forms of `U_i`, free entry, and the surplus recursion
  (`eq_30_4_5`, `eq_30_4_6`, `eq_30_4_9`).
* (30.4.10)-(30.4.14): `S_i(ε) = max{ε − R_i, 0}` (`eq_30_4_12`); integration by parts with a
  density, `∫_R^1 (ε − R) dG = Φ(R)` (`eq_30_4_13`, `olg_surplus_integral`), and the recursion
  (30.4.14) (`eq_30_4_14a`). Reservation productivity is strictly increasing in age and below `z`
  before the last period (`olg_res_strictAnti`, `eq_30_4_14`); footnote 15 (`olg_fn15`).
* (30.4.15)-(30.4.18): `U_i = z + βU_{i+1} + φθcκ_{i+1}/(1 − φ)`, `κ` and `U` decreasing in age,
  the wage `w_i(ε) = z + φ[ε − z + θcκ_{i+1}]`, decreasing in age (`eq_30_4_15`,
  `olg_kappa_anti`, `olg_U_strictMono`, `eq_30_4_18`, `olg_wage_decreasing`).
* Existence of a market tightness `θ` solving (30.4.6) with Cobb–Douglas matching, by the
  intermediate value theorem; `θ` and the `R_i`, `u_i` depend on each other
  (`olg_market_exists`).
* The uniform distribution satisfies all hypotheses on `G`, with `Φ(R) = (1 − R)²/2`
  (`olg_uniform`).
-/

namespace LS.MatchingMechanics

open Filter Topology MeasureTheory intervalIntegral LS.SearchMatchingLotteries

/-- `Φ(R) = ∫_R^1 [1 − G(ε)] dε`, the right side of (30.4.13). -/
noncomputable def olgPhi (G : ℝ → ℝ) (R : ℝ) : ℝ := ∫ e in R..1, (1 - G e)

/-- The reservation-productivity recursion indexed by time to retirement:
`R(0) = b`, `R(n + 1) = b − kΦ(R(n))` (LS, (30.4.14), (30.4.23)). -/
noncomputable def olgRes (b k : ℝ) (Φ : ℝ → ℝ) : ℕ → ℝ
  | 0 => b
  | n + 1 => b - k * Φ (olgRes b k Φ n)

/-- The unemployment rates (30.4.1): `olgUnemp f gr n` is `u_{n+1}`, with `u₁ = 1` and
`gr m = G(R_{m+1})`. -/
noncomputable def olgUnemp (f : ℝ) (gr : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => olgUnemp f gr n * (1 - f * (1 - gr (n + 1))) + (1 - olgUnemp f gr n) * gr (n + 1)

/-- LS, (30.4.1), p. 1292: with `0 ≤ θq ≤ 1` and `0 ≤ G ≤ 1`, every `u_i ∈ [0, 1]`. -/
theorem eq_30_4_1 {f : ℝ} {gr : ℕ → ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (hg : ∀ m, 0 ≤ gr m ∧ gr m ≤ 1) (n : ℕ) :
    0 ≤ olgUnemp f gr n ∧ olgUnemp f gr n ≤ 1 := by
  induction n with
  | zero => simp [olgUnemp]
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    obtain ⟨g0, g1⟩ := hg (n + 1)
    simp only [olgUnemp]
    have a : 0 ≤ f * (1 - gr (n + 1)) := mul_nonneg hf0 (by linarith)
    have b : f * (1 - gr (n + 1)) ≤ 1 := by nlinarith
    constructor
    · have := mul_nonneg h0 (by linarith : 0 ≤ 1 - f * (1 - gr (n + 1)))
      have := mul_nonneg (by linarith : 0 ≤ 1 - olgUnemp f gr n) g0
      linarith
    · nlinarith

/-- LS, (30.4.5), p. 1293: the two forms of the unemployed worker's value agree:
`z + βθq[∫E′ + G(R′)U′] + β(1 − θq)U′ = z + βU′ + βθq[∫E′ − (1 − G(R′))U′]`. -/
theorem eq_30_4_5 {z β f EI GR U' : ℝ} :
    z + β * f * (EI + GR * U') + β * (1 - f) * U' = z + β * U' + β * f * (EI - (1 - GR) * U') := by
  ring

/-- LS, (30.4.6), p. 1293: free entry `V = 0` in (30.4.3) gives `q(θ) = c/(βX)`, where
`X = ∑ (u_{i−1}/u)∫J_i dG` is the expected value of a new match. -/
theorem eq_30_4_6 {β c q X GV : ℝ} (hβ : 0 < β) (hX : 0 < X)
    (h3 : (0 : ℝ) = -c + β * q * (X + GV * 0) + β * (1 - q) * 0) : q = c / (β * X) := by
  rw [eq_div_iff (by positivity)]; linarith

/-- LS, (30.4.9), p. 1293: from (30.4.2), (30.4.4), the second form of (30.4.5) and the Nash
outcomes at age `i + 1` (`∫(E′ − U′) = φ∫S′`, `∫(J′ + E′ − U′) = ∫S′`, integrals over
`[R_{i+1}, 1]`), the match surplus is `S_i(ε) = ε − z + β[1 − θqφ]∫S′`. -/
theorem eq_30_4_9 {ε w z β f φ JI EI GR U' U SI J E : ℝ}
    (hJ : J = ε - w + β * (JI + GR * 0)) (hE : E = w + β * (EI + GR * U'))
    (hU : U = z + β * U' + β * f * (EI - (1 - GR) * U'))
    (hN1 : EI - (1 - GR) * U' = φ * SI) (hN2 : JI + EI - (1 - GR) * U' = SI) :
    J + E - U = ε - z + β * (1 - f * φ) * SI := by
  rw [hJ, hE, hU, hN1]; linear_combination β * hN2

/-- LS, (30.4.10)-(30.4.12), pp. 1294-1295: with `R_i = z − β[1 − θqφ]I` (30.4.11), the surplus
(30.4.10) is `S_i(ε) = max{ε − z + β[1 − θqφ]I, 0} = max{ε − R_i, 0}`. -/
theorem eq_30_4_12 {ε z k I R : ℝ} (h11 : R = z - k * I) :
    max (ε - z + k * I) 0 = max (ε - R) 0 := by
  rw [h11]; ring_nf

/-- LS, (30.4.13), p. 1295: **integration by parts.** If `G` has a density `g` on `[R, 1]`
(a one-sided derivative at the endpoints suffices) and `G(1) = 1`, then
`∫_R^1 (ε − R) dG(ε) = ∫_R^1 [1 − G(ε)] dε`. -/
theorem eq_30_4_13 {G g : ℝ → ℝ} {R : ℝ}
    (hG : ∀ x ∈ Set.uIcc R 1, HasDerivWithinAt G (g x) (Set.uIcc R 1) x)
    (hg : IntervalIntegrable g volume R 1) (hG1 : G 1 = 1) :
    ∫ e in R..1, (e - R) * g e = olgPhi G R := by
  have hu : ∀ x ∈ Set.uIcc R 1, HasDerivWithinAt (fun e ↦ e - R) 1 (Set.uIcc R 1) x :=
    fun x _ ↦ ((hasDerivAt_id x).sub_const R).hasDerivWithinAt
  have hIBP := integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu hG
    (intervalIntegrable_const (c := (1 : ℝ))) hg
  have hGc : ContinuousOn G (Set.uIcc R 1) := fun x hx ↦ (hG x hx).continuousWithinAt
  have hGi : IntervalIntegrable G volume R 1 := hGc.intervalIntegrable
  rw [hIBP, olgPhi, integral_sub intervalIntegrable_const hGi, hG1]
  simp

/-- LS, (30.4.10)-(30.4.13), pp. 1294-1295: for `lo ≤ R ≤ 1`, integrating the surplus
`max{ε − R, 0}` against a density `g` over the whole support `[lo, 1]` is the same as integrating
`ε − R` over `[R, 1]`. -/
theorem olg_surplus_integral {g : ℝ → ℝ} {lo R : ℝ} (hlo : lo ≤ R) (hR : R ≤ 1)
    (hg : IntervalIntegrable g volume lo 1) :
    ∫ e in lo..1, max (e - R) 0 * g e = ∫ e in R..1, (e - R) * g e := by
  have hc : Continuous (fun e : ℝ ↦ max (e - R) 0) := by fun_prop
  have s1 : Set.uIcc lo R ⊆ Set.uIcc lo 1 := by
    rw [Set.uIcc_of_le hlo, Set.uIcc_of_le (hlo.trans hR)]
    exact Set.Icc_subset_Icc le_rfl hR
  have s2 : Set.uIcc R 1 ⊆ Set.uIcc lo 1 := by
    rw [Set.uIcc_of_le hR, Set.uIcc_of_le (hlo.trans hR)]
    exact Set.Icc_subset_Icc hlo le_rfl
  have h1 : IntervalIntegrable (fun e ↦ max (e - R) 0 * g e) volume lo R :=
    (hg.mono_set s1).continuousOn_mul hc.continuousOn
  have h2 : IntervalIntegrable (fun e ↦ max (e - R) 0 * g e) volume R 1 :=
    (hg.mono_set s2).continuousOn_mul hc.continuousOn
  rw [← integral_add_adjacent_intervals h1 h2]
  have e1 : ∫ e in lo..R, max (e - R) 0 * g e = 0 := by
    rw [← integral_zero (a := lo) (b := R) (μ := volume)]
    refine integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hlo] at hx
    simp [max_eq_right (by linarith [hx.2] : x - R ≤ 0)]
  have e2 : ∫ e in R..1, max (e - R) 0 * g e = ∫ e in R..1, (e - R) * g e := by
    refine integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hR] at hx
    simp [max_eq_left (by linarith [hx.1] : 0 ≤ x - R)]
  rw [e1, e2, zero_add]

/-- LS, (30.4.14a), p. 1295: (30.4.11) with the surplus `S_{i+1}(ε) = max{ε − R_{i+1}, 0}`
integrated over the support `[lo, 1]` gives `R_i = z − β[1 − θqφ]Φ(R_{i+1})`. -/
theorem eq_30_4_14a {G g : ℝ → ℝ} {lo R' z k : ℝ} (hlo : lo ≤ R') (hR : R' ≤ 1)
    (hG : ∀ x ∈ Set.uIcc R' 1, HasDerivWithinAt G (g x) (Set.uIcc R' 1) x)
    (hg : IntervalIntegrable g volume lo 1) (hG1 : G 1 = 1) :
    z - k * ∫ e in lo..1, max (e - R') 0 * g e = z - k * olgPhi G R' := by
  have s2 : Set.uIcc R' 1 ⊆ Set.uIcc lo 1 := by
    rw [Set.uIcc_of_le hR, Set.uIcc_of_le (hlo.trans hR)]
    exact Set.Icc_subset_Icc hlo le_rfl
  have hg' : IntervalIntegrable g volume R' 1 := hg.mono_set s2
  rw [olg_surplus_integral hlo hR hg, eq_30_4_13 hG hg' hG1]

/-- LS, footnote 16, p. 1299: `∫_R^1 ε dG(ε) = R[1 − G(R)] + ∫_R^1 [1 − G(ε)] dε`. -/
theorem olg_fn16 {G g : ℝ → ℝ} {R : ℝ}
    (hG : ∀ x ∈ Set.uIcc R 1, HasDerivWithinAt G (g x) (Set.uIcc R 1) x)
    (hg : IntervalIntegrable g volume R 1) (hG1 : G 1 = 1) :
    ∫ e in R..1, e * g e = R * (1 - G R) + olgPhi G R := by
  have hu : ∀ x ∈ Set.uIcc R 1, HasDerivWithinAt (fun e ↦ e) 1 (Set.uIcc R 1) x :=
    fun x _ ↦ (hasDerivAt_id x).hasDerivWithinAt
  have hIBP := integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu hG
    (intervalIntegrable_const (c := (1 : ℝ))) hg
  have hGc : ContinuousOn G (Set.uIcc R 1) := fun x hx ↦ (hG x hx).continuousWithinAt
  have hGi : IntervalIntegrable G volume R 1 := hGc.intervalIntegrable
  rw [hIBP, olgPhi, integral_sub intervalIntegrable_const hGi, hG1]
  simp
  ring

/-- Properties of `Φ` for a continuous `G` with `G(ε) < 1` below the top of the support:
`Φ(R) > 0` for `R < 1`, `Φ` is strictly decreasing on `(−∞, 1]`, and `Φ` is continuous. -/
theorem olg_phi_props {G : ℝ → ℝ} (hGc : Continuous G) (hG1 : ∀ x < 1, G x < 1) :
    (∀ R < 1, 0 < olgPhi G R) ∧ (∀ a b, a < b → b ≤ 1 → olgPhi G b < olgPhi G a) ∧
    Continuous (olgPhi G) := by
  have hint : ∀ a b, IntervalIntegrable (fun e ↦ 1 - G e) volume a b :=
    fun a b ↦ (continuous_const.sub hGc).intervalIntegrable a b
  have hpos : ∀ a b, a < b → b ≤ 1 → 0 < ∫ e in a..b, (1 - G e) := fun a b hab hb ↦
    intervalIntegral_pos_of_pos_on (hint a b)
      (fun x hx ↦ by have := hG1 x (by linarith [hx.2]); linarith) hab
  refine ⟨fun R hR ↦ hpos R 1 hR le_rfl, fun a b hab hb ↦ ?_, ?_⟩
  · simp only [olgPhi]
    rw [← integral_add_adjacent_intervals (hint a b) (hint b 1)]
    linarith [hpos a b hab hb]
  · have : olgPhi G = fun R ↦ -∫ e in (1 : ℝ)..R, (1 - G e) := by
      funext R; simp only [olgPhi]; rw [integral_symm]
    rw [this]
    exact (continuous_primitive hint 1).neg

/-- LS, (30.4.14) and (30.4.23), pp. 1295, 1299: **backward induction.** If `k > 0`, `b < 1`,
`Φ > 0` below one and `Φ` is strictly decreasing on `(−∞, 1]`, then `R(n + 1) = b − kΦ(R(n))`,
`R(0) = b` is strictly decreasing in the time to retirement `n` (strictly increasing in age), and
every `R(n + 1) < b`. -/
theorem olg_res_strictAnti {b k : ℝ} {Φ : ℝ → ℝ} (hk : 0 < k) (hb : b < 1)
    (hpos : ∀ R < 1, 0 < Φ R) (hanti : ∀ a c, a < c → c ≤ 1 → Φ c < Φ a) :
    StrictAnti (olgRes b k Φ) ∧ ∀ n, olgRes b k Φ (n + 1) < b := by
  have hle : ∀ n, olgRes b k Φ n ≤ b := by
    intro n
    induction n with
    | zero => simp [olgRes]
    | succ n ih =>
      simp only [olgRes]
      have := hpos _ (lt_of_le_of_lt ih hb)
      nlinarith
  have hlt : ∀ n, olgRes b k Φ (n + 1) < b := by
    intro n
    simp only [olgRes]
    have := hpos _ (lt_of_le_of_lt (hle n) hb)
    nlinarith
  refine ⟨strictAnti_nat_of_succ_lt fun n ↦ ?_, hlt⟩
  induction n with
  | zero => simpa [olgRes] using hlt 0
  | succ n ih =>
    have h1 := hanti _ _ ih ((hle n).trans hb.le)
    change b - k * Φ (olgRes b k Φ (n + 1)) < olgRes b k Φ (n + 1)
    have e : olgRes b k Φ (n + 1) = b - k * Φ (olgRes b k Φ n) := rfl
    rw [e] at h1 ⊢
    nlinarith

/-- LS, (30.4.14), p. 1295: in the market economy (`β > 0`, `θqφ < 1`, `z < 1`), `R_T = z`, the
reservation productivity is strictly increasing in age, and `R_i < z` for every `i < T`. -/
theorem eq_30_4_14 {G : ℝ → ℝ} {z β f φ : ℝ} (hGc : Continuous G) (hG1 : ∀ x < 1, G x < 1)
    (hβ : 0 < β) (hfφ : f * φ < 1) (hz : z < 1) :
    olgRes z (β * (1 - f * φ)) (olgPhi G) 0 = z ∧
    StrictAnti (olgRes z (β * (1 - f * φ)) (olgPhi G)) ∧
    ∀ n, olgRes z (β * (1 - f * φ)) (olgPhi G) (n + 1) < z := by
  obtain ⟨hp, ha, -⟩ := olg_phi_props hGc hG1
  have hk : 0 < β * (1 - f * φ) := mul_pos hβ (by linarith)
  exact ⟨rfl, olg_res_strictAnti hk hz hp ha⟩

/-- LS, p. 1295: the match surplus `S_i(ε) = max{ε − R_i, 0}` is decreasing in age, and its
integral `Φ(R_i)` strictly decreasing in age. -/
theorem olg_surplus_anti {G : ℝ → ℝ} {z β f φ : ℝ} (hGc : Continuous G)
    (hG1 : ∀ x < 1, G x < 1) (hβ : 0 < β) (hfφ : f * φ < 1) (hz : z < 1) (n : ℕ) (ε : ℝ) :
    max (ε - olgRes z (β * (1 - f * φ)) (olgPhi G) n) 0 ≤
      max (ε - olgRes z (β * (1 - f * φ)) (olgPhi G) (n + 1)) 0 ∧
    olgPhi G (olgRes z (β * (1 - f * φ)) (olgPhi G) n) <
      olgPhi G (olgRes z (β * (1 - f * φ)) (olgPhi G) (n + 1)) := by
  obtain ⟨-, hanti, hlt⟩ := eq_30_4_14 hGc hG1 hβ hfφ hz
  have h := hanti (Nat.lt_succ_self n)
  have hle : olgRes z (β * (1 - f * φ)) (olgPhi G) n ≤ 1 := by
    cases n with
    | zero => exact hz.le
    | succ m => exact ((hlt m).trans hz).le
  refine ⟨max_le_max (by linarith) le_rfl, (olg_phi_props hGc hG1).2.1 _ _ h hle⟩

/-- LS, footnote 15, p. 1294: with `φ = 1` and a job-finding probability `0 ≤ θq ≤ 1`, the
reservation productivity before the last period is below `z` iff `θq < 1`. -/
theorem olg_fn15 {G : ℝ → ℝ} {z β f : ℝ} (hGc : Continuous G) (hG1 : ∀ x < 1, G x < 1)
    (hβ : 0 < β) (hf1 : f ≤ 1) (hz : z < 1) (n : ℕ) :
    olgRes z (β * (1 - f * 1)) (olgPhi G) (n + 1) < z ↔ f < 1 := by
  constructor
  · intro h
    by_contra hf
    have hf' : f = 1 := le_antisymm hf1 (not_lt.1 hf)
    simp [olgRes, hf'] at h
  · intro hf
    exact (eq_30_4_14 hGc hG1 hβ (by linarith) hz).2.2 n

/-- LS, (30.4.15)-(30.4.16), p. 1296: substituting the Nash outcome `∫(E′ − U′) = φI′` into
(30.4.5) and free entry `q = c/(β(1 − φ)W)` (30.4.6 with `J = (1 − φ)S`), with
`κ_{i+1} = I′/W`, gives `U_i = z + βU_{i+1} + φθcκ_{i+1}/(1 − φ)`. -/
theorem eq_30_4_15 {z β θ q φ c I' W U U' : ℝ} (hβ : 0 < β) (hφ1 : φ < 1) (hW : 0 < W)
    (hU : U = z + β * U' + β * (θ * q) * (φ * I')) (hq : q = c / (β * (1 - φ) * W)) :
    U = z + β * U' + φ / (1 - φ) * θ * c * (I' / W) := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  rw [hU, hq]; field_simp

/-- LS, p. 1296: since the surplus integrals `I_i = Φ(R_i)` are strictly decreasing in age,
so are `κ_i = I_i/W` (indexed by time to retirement, `κ` is strictly increasing). -/
theorem olg_kappa_anti {I : ℕ → ℝ} {W : ℝ} (hW : 0 < W) (hI : StrictMono I) :
    StrictMono (fun n ↦ I n / W) :=
  fun _ _ h ↦ div_lt_div_of_pos_right (hI h) hW

/-- The value of unemployment indexed by `m = T + 1 − i`: `U(0) = U_{T+1} = 0`,
`U(m + 1) = z + βU(m) + aκ(m)` with `a = φθc/(1 − φ)` (LS, (30.4.15)). -/
noncomputable def olgUval (z β a : ℝ) (κ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => z + β * olgUval z β a κ m + a * κ m

/-- LS, p. 1296: starting from `U_{T+1} = 0` and working backwards, `U_i` is strictly decreasing
in age when `z > 0`, `β > 0`, `a ≥ 0` and `κ` decreases with age (`κ_{T+1} = 0`). -/
theorem olg_U_strictMono {z β a : ℝ} {κ : ℕ → ℝ} (hz : 0 < z) (hβ : 0 < β) (ha : 0 ≤ a)
    (hκ : Monotone κ) (hκ0 : 0 ≤ κ 0) : StrictMono (olgUval z β a κ) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  induction m with
  | zero => simp only [olgUval]; nlinarith
  | succ m ih =>
    have e1 : olgUval z β a κ (m + 2) = z + β * olgUval z β a κ (m + 1) + a * κ (m + 1) := rfl
    have e2 : olgUval z β a κ (m + 1) = z + β * olgUval z β a κ m + a * κ m := rfl
    rw [e1]
    have hk := hκ (Nat.le_succ m)
    have : 0 < β * (olgUval z β a κ (m + 1) - olgUval z β a κ m) := mul_pos hβ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hk ha]

/-- LS, (30.4.17)-(30.4.18), pp. 1296-1297: from (30.4.2) and (30.4.4) (with `V = 0`), the Nash
split (30.4.17) at age `i`, its integrated form at age `i + 1`,
`∫[E′ − φ(J′ + E′)] = (1 − φ)(1 − G(R′))U′`, and (30.4.15), the wage is
`w_i(ε) = φε + (1 − φ)[U_i − βU_{i+1}] = z + φ[ε − z + θcκ_{i+1}]`. -/
theorem eq_30_4_18 {ε w z β φ θ c κ' JI EI GR U' U J E : ℝ} (hφ1 : φ < 1)
    (hJ : J = ε - w + β * (JI + GR * 0)) (hE : E = w + β * (EI + GR * U'))
    (hN : E - U = φ * (J + E - U)) (hNI : EI - φ * (JI + EI) = (1 - φ) * ((1 - GR) * U'))
    (h15 : U = z + β * U' + φ / (1 - φ) * θ * c * κ') :
    w = φ * ε + (1 - φ) * (U - β * U') ∧ w = z + φ * (ε - z + θ * c * κ') := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  have key : w = φ * ε + (1 - φ) * (U - β * U') := by
    rw [hJ, hE] at hN; linear_combination hN - β * hNI
  refine ⟨key, ?_⟩
  rw [key, h15]; field_simp; ring

/-- LS, p. 1297: at a fixed productivity, wages are strictly decreasing in age,
`w_i(ε) − w_{i+1}(ε) = φθc(κ_{i+1} − κ_{i+2}) > 0`, and in the last period `κ_{T+1} = 0` gives
`w_T(ε) = z + φ(ε − z)`; with `φ = 0` the wage is `z` (footnote 15). -/
theorem olg_wage_decreasing {z φ θ c ε κ1 κ2 : ℝ} (hφ : 0 < φ) (hθ : 0 < θ) (hc : 0 < c)
    (hκ : κ2 < κ1) :
    z + φ * (ε - z + θ * c * κ2) < z + φ * (ε - z + θ * c * κ1) ∧
    z + φ * (ε - z + θ * c * 0) = z + φ * (ε - z) ∧
    z + 0 * (ε - z + θ * c * κ1) = z := by
  refine ⟨?_, by ring, by ring⟩
  have : θ * c * κ2 < θ * c * κ1 := mul_lt_mul_of_pos_left hκ (by positivity)
  nlinarith

/-- LS, p. 1292: the uniform distribution on `[0, 1]`, `G(ε) = max{0, min{ε, 1}}`, is continuous,
`G(ε) < 1` for `ε < 1`, `G(1) = 1`, `0 ≤ G ≤ 1`, it has the density `1` on every `[R, 1]` with
`0 ≤ R`, and `Φ(R) = (1 − R)²/2` there. -/
theorem olg_uniform :
    let G : ℝ → ℝ := fun e ↦ max 0 (min e 1)
    Continuous G ∧ (∀ x < 1, G x < 1) ∧ G 1 = 1 ∧ (∀ x, 0 ≤ G x ∧ G x ≤ 1) ∧
    (∀ R, 0 ≤ R → R ≤ 1 →
      (∀ x ∈ Set.uIcc R 1, HasDerivWithinAt G 1 (Set.uIcc R 1) x) ∧
      olgPhi G R = (1 - R) ^ 2 / 2) := by
  intro G
  refine ⟨by fun_prop, fun x hx ↦ ?_, by simp [G], fun x ↦ ⟨le_max_left _ _, ?_⟩,
    fun R hR0 hR1 ↦ ?_⟩
  · simp only [G, min_eq_left hx.le]
    exact max_lt (by norm_num) hx
  · exact max_le (by norm_num) (min_le_right _ _)
  · have hEq : Set.EqOn G id (Set.uIcc R 1) := by
      intro y hy
      rw [Set.uIcc_of_le hR1] at hy
      simp [G, min_eq_left hy.2, max_eq_right (hR0.trans hy.1)]
    refine ⟨fun x hx ↦ (hasDerivWithinAt_id x _).congr hEq (hEq hx), ?_⟩
    simp only [olgPhi]
    rw [integral_congr (g := fun e ↦ 1 - e) (fun y hy ↦ by simp only [hEq hy, id]),
      integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
    simp
    ring

/-- The continuity of `θ ↦ R(n)` when the coefficient `k(θ)` is continuous. -/
theorem olg_res_continuousOn {b : ℝ} {Φ : ℝ → ℝ} {k : ℝ → ℝ} {s : Set ℝ} (hΦ : Continuous Φ)
    (hk : ContinuousOn k s) (n : ℕ) : ContinuousOn (fun θ ↦ olgRes b (k θ) Φ n) s := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih => exact continuousOn_const.sub (hk.mul (hΦ.comp_continuousOn ih))

/-- The continuity of `θ ↦ u_{n+1}` when `θq(θ)` and the `G(R_i(θ))` are continuous. -/
theorem olg_unemp_continuousOn {f : ℝ → ℝ} {gr : ℝ → ℕ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ∀ m, ContinuousOn (fun θ ↦ gr θ m) s) (n : ℕ) :
    ContinuousOn (fun θ ↦ olgUnemp (f θ) (gr θ) n) s := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    exact (ih.mul (continuousOn_const.sub (hf.mul (continuousOn_const.sub (hg _))))).add
      ((continuousOn_const.sub ih).mul (hg _))

/-- The job-finding probability `θq(θ) = Aθ^{1−α}` (written `θ·Aθ^{−α}`) of Cobb–Douglas
matching. -/
noncomputable def olgF (A α θ : ℝ) : ℝ := θ * cdq A α θ

/-- The weighted surplus `W(θ) = ∑_{i=2}^T (u_{i−1}/u)Φ(R_i)` of the market economy as a function
of `θ` (LS, (30.4.6) with `J = (1 − φ)S`), where `R_i` solves (30.4.14) and `u_i` (30.4.1). -/
noncomputable def olgW (G : ℝ → ℝ) (A α β φ z : ℝ) (T : ℕ) (θ : ℝ) : ℝ :=
  let R : ℕ → ℝ := olgRes z (β * (1 - olgF A α θ * φ)) (olgPhi G)
  let u : ℕ → ℝ := olgUnemp (olgF A α θ) (fun m ↦ G (R (T - (m + 1))))
  ∑ n ∈ Finset.range (T - 1), u n / (∑ j ∈ Finset.range T, u j) * olgPhi G (R (T - (n + 2)))

/-- LS, (30.4.6), pp. 1293, 1296: **existence of the market equilibrium tightness.** With
Cobb–Douglas matching, `0 < α`, `0 ≤ φ < 1`, `c > 0`, `z < 1`, `T ≥ 2`, a continuous `G` with
`0 ≤ G ≤ 1` and `G < 1` below one, and any `θ̄ > 0` with `θ̄q(θ̄) ≤ 1` and
`β(1 − φ)q(θ̄)W(θ̄) ≤ c` (the vacancy cost is not too small), there is `θ ∈ (0, θ̄]` solving the
free-entry condition `q(θ) = c/(β(1 − φ)W(θ))`, where the reservation productivities and the
unemployment rates in `W` are themselves those generated by `θ`. -/
theorem olg_market_exists {G : ℝ → ℝ} {A α β φ c z θhi : ℝ} {T : ℕ} (hA : 0 < A)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hc : 0 < c)
    (hz : z < 1) (hT : 2 ≤ T) (hGc : Continuous G) (hG1 : ∀ x < 1, G x < 1)
    (hG01 : ∀ x, 0 ≤ G x ∧ G x ≤ 1) (hθhi : 0 < θhi) (hfhi : olgF A α θhi ≤ 1)
    (hhi : β * (1 - φ) * cdq A α θhi * olgW G A α β φ z T θhi ≤ c) :
    ∃ θ, 0 < θ ∧ θ ≤ θhi ∧ cdq A α θ = c / (β * (1 - φ) * olgW G A α β φ z T θ) := by
  obtain ⟨hΦpos, hΦanti, hΦc⟩ := olg_phi_props hGc hG1
  have h1φ : 0 < 1 - φ := by linarith
  -- the job-finding probability is `Aθ^{1−α}`, increasing and continuous on `θ > 0`
  have hfpow : ∀ θ, 0 < θ → olgF A α θ = A * θ ^ (1 - α) := by
    intro θ hθ
    simp only [olgF, cdq]
    rw [Real.rpow_sub hθ, Real.rpow_one, Real.rpow_neg hθ.le]
    field_simp
  have hf0 : ∀ θ, 0 < θ → 0 ≤ olgF A α θ := fun θ hθ ↦ by
    rw [hfpow θ hθ]; positivity
  have hf1 : ∀ θ, 0 < θ → θ ≤ θhi → olgF A α θ ≤ 1 := by
    intro θ hθ hle
    rw [hfpow θ hθ]
    rw [hfpow θhi hθhi] at hfhi
    have := Real.rpow_le_rpow hθ.le hle (by linarith : 0 ≤ 1 - α)
    nlinarith
  -- lower bound for `W` on `(0, θ̄]`
  have hWlow : ∀ θ, 0 < θ → θ ≤ θhi →
      olgPhi G z / T ≤ olgW G A α β φ z T θ := by
    intro θ hθ hle
    set k := β * (1 - olgF A α θ * φ) with hkdef
    have hk : 0 < k := mul_pos hβ (by nlinarith [hf1 θ hθ hle, hf0 θ hθ])
    set R := olgRes z k (olgPhi G) with hRdef
    have hRle : ∀ n, R n ≤ z := by
      intro n; cases n with
      | zero => exact le_rfl
      | succ n => exact ((olg_res_strictAnti hk hz hΦpos hΦanti).2 n).le
    set u := olgUnemp (olgF A α θ) (fun m ↦ G (R (T - (m + 1)))) with hudef
    have hu01 : ∀ n, 0 ≤ u n ∧ u n ≤ 1 :=
      eq_30_4_1 (hf0 θ hθ) (hf1 θ hθ hle) (fun m ↦ hG01 _)
    have hutot0 : 1 ≤ ∑ j ∈ Finset.range T, u j := by
      have h0 : u 0 = 1 := rfl
      have := Finset.single_le_sum (f := u) (fun j _ ↦ (hu01 j).1)
        (Finset.mem_range.2 (by omega : 0 < T))
      linarith
    have hutotT : ∑ j ∈ Finset.range T, u j ≤ T := by
      have := Finset.sum_le_sum (s := Finset.range T) (fun j _ ↦ (hu01 j).2)
      simpa using this
    have hPhiz : ∀ n, olgPhi G z ≤ olgPhi G (R n) := by
      intro n
      rcases (hRle n).lt_or_eq with h | h
      · exact (hΦanti _ _ h hz.le).le
      · rw [h]
    have hterm : ∀ n ∈ Finset.range (T - 1),
        0 ≤ u n / (∑ j ∈ Finset.range T, u j) * olgPhi G (R (T - (n + 2))) := by
      intro n _
      exact mul_nonneg (div_nonneg (hu01 n).1 (by linarith))
        (hΦpos _ (lt_of_le_of_lt (hRle _) hz)).le
    have hsingle := Finset.single_le_sum hterm (Finset.mem_range.2 (by omega : 0 < T - 1))
    have hW : olgW G A α β φ z T θ =
        ∑ n ∈ Finset.range (T - 1),
          u n / (∑ j ∈ Finset.range T, u j) * olgPhi G (R (T - (n + 2))) := rfl
    rw [hW]
    refine le_trans ?_ hsingle
    have h0 : u 0 = 1 := rfl
    rw [h0]
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    have hz0 : 0 < olgPhi G z := hΦpos z hz
    have hutp : 0 < ∑ j ∈ Finset.range T, u j := by linarith
    calc olgPhi G z / T ≤ olgPhi G z / (∑ j ∈ Finset.range T, u j) :=
          div_le_div_of_nonneg_left hz0.le hutp hutotT
      _ ≤ 1 / (∑ j ∈ Finset.range T, u j) * olgPhi G (R (T - (0 + 2))) := by
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right (hPhiz _) hutp.le
  -- continuity of `W` on `(0, ∞)`
  have hfc : ContinuousOn (olgF A α) (Set.Ioi 0) := by
    intro θ hθ
    have : ContinuousAt (fun t : ℝ ↦ t * (A * t ^ (-α))) θ :=
      continuousAt_id.mul (continuousAt_const.mul
        (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hθ))))
    exact this.continuousWithinAt
  have hkc : ContinuousOn (fun θ ↦ β * (1 - olgF A α θ * φ)) (Set.Ioi 0) :=
    continuousOn_const.mul (continuousOn_const.sub (hfc.mul continuousOn_const))
  have hRc := fun n ↦ olg_res_continuousOn (b := z) hΦc hkc n
  have huc := olg_unemp_continuousOn hfc
    (gr := fun θ m ↦ G (olgRes z (β * (1 - olgF A α θ * φ)) (olgPhi G) (T - (m + 1))))
    (fun m ↦ hGc.comp_continuousOn (hRc _))
  have hWc : ContinuousOn (olgW G A α β φ z T) (Set.Icc 0 θhi ∩ Set.Ioi 0) := by
    have hsub : Set.Icc 0 θhi ∩ Set.Ioi 0 ⊆ Set.Ioi 0 := Set.inter_subset_right
    refine continuousOn_finsetSum _ fun n _ ↦ ?_
    refine ((huc n).mono hsub).div (continuousOn_finsetSum _ fun j _ ↦ (huc j).mono hsub)
      (fun θ hθ ↦ ?_) |>.mul ((hΦc.comp_continuousOn (hRc _)).mono hsub)
    have hu01 := eq_30_4_1 (hf0 θ hθ.2) (hf1 θ hθ.2 hθ.1.2)
      (gr := fun m ↦ G (olgRes z (β * (1 - olgF A α θ * φ)) (olgPhi G) (T - (m + 1))))
      (fun m ↦ hG01 _)
    have := Finset.single_le_sum (f := fun j ↦ olgUnemp (olgF A α θ)
      (fun m ↦ G (olgRes z (β * (1 - olgF A α θ * φ)) (olgPhi G) (T - (m + 1)))) j)
      (fun j _ ↦ (hu01 j).1) (Finset.mem_range.2 (by omega : 0 < T))
    have h0 : olgUnemp (olgF A α θ)
      (fun m ↦ G (olgRes z (β * (1 - olgF A α θ * φ)) (olgPhi G) (T - (m + 1)))) 0 = 1 := rfl
    simp only [h0] at this
    exact ne_of_gt (by linarith)
  -- choose the lower end `θ₀`
  have hΦz := hΦpos z hz
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  obtain ⟨θs, ⟨hθs, hqs⟩, -⟩ := fs_cdq_existsUnique hA hα0
    (div_pos (mul_pos hc hTpos) (mul_pos (mul_pos hβ h1φ) hΦz) :
      0 < c * T / (β * (1 - φ) * olgPhi G z))
  set θ0 := min θhi θs with hθ0
  have hθ0pos : 0 < θ0 := lt_min hθhi hθs
  have hθ0le : θ0 ≤ θhi := min_le_left _ _
  have hq0 : cdq A α θs ≤ cdq A α θ0 := by
    simp only [cdq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hθ0pos (min_le_right _ _) (by linarith)) hA.le
  set F : ℝ → ℝ := fun θ ↦ β * (1 - φ) * cdq A α θ * olgW G A α β φ z T θ with hF
  have hF0 : c ≤ F θ0 := by
    have hW0 := hWlow θ0 hθ0pos hθ0le
    have hcq0 : 0 ≤ cdq A α θ0 := (le_of_lt (fs_cdq_strict (α := α) hA hθ0pos).2.2)
    have hb : 0 < β * (1 - φ) := mul_pos hβ h1φ
    calc c = β * (1 - φ) * cdq A α θs * (olgPhi G z / T) := by
            rw [hqs]; field_simp
      _ ≤ β * (1 - φ) * cdq A α θ0 * (olgPhi G z / T) := by
            have : 0 ≤ olgPhi G z / T := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq0 hb.le) this
      _ ≤ F θ0 := by
            simp only [hF]
            exact mul_le_mul_of_nonneg_left hW0 (mul_nonneg hb.le hcq0)
  have hFc : ContinuousOn F (Set.Icc θ0 θhi) := by
    have hsub : Set.Icc θ0 θhi ⊆ Set.Icc 0 θhi ∩ Set.Ioi 0 := fun θ hθ ↦
      ⟨⟨hθ0pos.le.trans hθ.1, hθ.2⟩, lt_of_lt_of_le hθ0pos hθ.1⟩
    have hcq : ContinuousOn (cdq A α) (Set.Icc θ0 θhi) := fun θ hθ ↦
      (continuousAt_const.mul (Real.continuousAt_rpow_const _ _
        (Or.inl (ne_of_gt (lt_of_lt_of_le hθ0pos hθ.1))))).continuousWithinAt
    exact (continuousOn_const.mul hcq).mul (hWc.mono hsub)
  obtain ⟨θ, hθI, hθF⟩ := intermediate_value_Icc' hθ0le hFc ⟨hhi, hF0⟩
  have hθpos : 0 < θ := lt_of_lt_of_le hθ0pos hθI.1
  have hWθ : 0 < olgW G A α β φ z T θ :=
    lt_of_lt_of_le (div_pos hΦz hTpos) (hWlow θ hθpos hθI.2)
  refine ⟨θ, hθpos, hθI.2, ?_⟩
  rw [eq_div_iff (by positivity)]
  simp only [hF] at hθF
  linarith

end LS.MatchingMechanics
