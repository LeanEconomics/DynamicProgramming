/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSMatchingMechanics.OLGMarket
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Directed search: age-specific matching functions

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §30.5.1-30.5.3,
pp. 1303-1309 (after Menzio, Telyukova and Visschers).

Each age has its own matching function. Indices are times to retirement `n = T − i`
(`n = 0` is age `T`); `β̃ = β(1 − s)`, `β(1 + r) = 1`, Cobb–Douglas `q(θ) = Aθ^{−α}`.

* (30.5.5), (30.5.8), (30.5.9): free entry, the unemployed value, and the surplus recursion
  `Sᵢ = y − z − φcθᵢ/(1 − φ) + β̃S_{i+1}` with its forward solution (`eq_30_5_5`, `eq_30_5_8`,
  `eq_30_5_9`, `ds_forward`, `eq_30_5_9_sum`).
* (30.5.10)-(30.5.14): the two wage expressions and the tightness equation (`eq_30_5_10`,
  `eq_30_5_11`, `eq_30_5_12`, `eq_30_5_13`, `eq_30_5_14`). The middle term printed after
  (30.5.11), `1 − r − (1 − s)`, should be `1 + r − (1 − s)` (`ds_slip_30_5_11`).
* The backward recursion `θ_T = 0`, `q(θᵢ) = c/(β(1 − φ)S_{i+1})` (`dsTheta`, `dsS`, `dsTight`)
  solves (30.5.14) at every age, uniquely (`ds_eqm_30_5_14`, `ds_eqm_unique`), and with the
  values it defines every Bellman equation (30.5.1)-(30.5.7) holds: a block-recursive equilibrium
  (`ds_equilibrium`). (30.5.15) (`eq_30_5_15`); footnote 18 (`ds_fn18`).
* §30.5.2, **corrected**: if the infinitely-lived tightness `θ^∞` satisfies
  `φθ^∞q(θ^∞) < α(1 − s)`, then `0 < Sᵢ < S^∞`, surpluses and tightnesses strictly decrease with
  age, `θᵢ < θ^∞`, the job-finding rate decreases with age (`ds_monotone`), and young workers'
  tightness converges to `θ^∞` (`ds_tendsto`); an instance (`ds_instance`). Without such a
  condition the claims fail (`ds_counterexample`).
* (30.5.16): the steady-state unemployment rates stay in `[0, 1]` (`eq_30_5_16`).
-/

namespace LS.MatchingMechanics

open Filter Topology LS.SearchMatchingLotteries

/-- LS, (30.5.5), p. 1303: `V_i = −c + βq(θᵢ)J_{i+1} = 0` iff `q(θᵢ) = c/(βJ_{i+1})`. -/
theorem eq_30_5_5 {β c q J' : ℝ} (hβ : 0 < β) (hJ : 0 < J') :
    (0 : ℝ) = -c + β * q * J' ↔ q = c / (β * J') := by
  rw [eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- LS, (30.5.8), p. 1304: substituting (30.5.5) and the Nash split (30.5.7) at age `i + 1` into
(30.5.4) gives `Uᵢ = z + βU_{i+1} + φcθᵢ/(1 − φ)`. -/
theorem eq_30_5_8 {z β θ q c φ U U' E' J' : ℝ} (hβ : 0 < β) (hJ : 0 < J') (hφ1 : φ < 1)
    (h4 : U = z + β * θ * q * E' + β * (1 - θ * q) * U') (h5 : q = c / (β * J'))
    (h7 : E' - U' = φ / (1 - φ) * J') :
    U = z + β * U' + φ / (1 - φ) * c * θ := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  have : U = z + β * U' + β * θ * q * (E' - U') := by rw [h4]; ring
  rw [this, h7, h5]; field_simp

/-- LS, (30.5.9), p. 1304: from (30.5.1), (30.5.3), (30.5.8) and `S_{i+1} = J_{i+1} + E_{i+1} −
U_{i+1}`, the surplus satisfies `Sᵢ = y − z − φcθᵢ/(1 − φ) + β(1 − s)S_{i+1}`. -/
theorem eq_30_5_9 {y z w β s c θ φ J J' E E' U U' : ℝ} (h1 : J = y - w + β * (1 - s) * J')
    (h3 : E = w + β * ((1 - s) * E' + s * U')) (h8 : U = z + β * U' + φ / (1 - φ) * c * θ) :
    J + E - U = y - z - φ / (1 - φ) * c * θ + β * (1 - s) * (J' + E' - U') := by
  rw [h1, h3, h8]; ring

/-- Solving a recursion forward (LS, (30.5.9), (30.5.10), (30.5.12)): if `S(0) = a(0)` and
`S(n + 1) = a(n + 1) + β̃S(n)`, then `S(n) = ∑_{j=0}^{n} β̃^j a(n − j)`. -/
theorem ds_forward {S a : ℕ → ℝ} {bt : ℝ} (h0 : S 0 = a 0)
    (h : ∀ n, S (n + 1) = a (n + 1) + bt * S n)
    (n : ℕ) : S n = ∑ j ∈ Finset.range (n + 1), bt ^ j * a (n - j) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [h, ih, Finset.sum_range_succ' _ (n + 1), Finset.mul_sum]
    simp only [pow_zero, one_mul, Nat.sub_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ, Nat.add_sub_add_right]; ring

/-- LS, (30.5.9), p. 1304, last line: with `S_{T+1} = 0`, the surplus at time to retirement `n` is
`∑_{j=0}^{n} β̃^j[y − z − φcθ_{n−j}/(1 − φ)]`. -/
theorem eq_30_5_9_sum {S θ : ℕ → ℝ} {y z c φ bt : ℝ}
    (h0 : S 0 = y - z - φ / (1 - φ) * c * θ 0)
    (h : ∀ n, S (n + 1) = y - z - φ / (1 - φ) * c * θ (n + 1) + bt * S n) (n : ℕ) :
    S n = ∑ j ∈ Finset.range (n + 1), bt ^ j * (y - z - φ / (1 - φ) * c * θ (n - j)) :=
  ds_forward (a := fun m ↦ y - z - φ / (1 - φ) * c * θ m) h0 h n

/-- LS, (30.5.10), p. 1304: solving (30.5.1) forward,
`J_{i+1} = (1 − β̃^{T−i})/(1 − β̃)·y − ∑ β̃^j w_{i+1+j}` (here `n + 1 = T − i`). -/
theorem eq_30_5_10 {J w : ℕ → ℝ} {y bt : ℝ} (hb : bt ≠ 1) (h0 : J 0 = y - w 0)
    (h : ∀ n, J (n + 1) = y - w (n + 1) + bt * J n) (n : ℕ) :
    J n = (1 - bt ^ (n + 1)) / (1 - bt) * y -
      ∑ j ∈ Finset.range (n + 1), bt ^ j * w (n - j) := by
  rw [ds_forward (a := fun m ↦ y - w m) h0 h n]
  have hb' : (1 - bt) ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
  have hg := geom_sum_mul_neg bt (n + 1)
  have : ∑ j ∈ Finset.range (n + 1), bt ^ j * (y - w (n - j)) =
      (∑ j ∈ Finset.range (n + 1), bt ^ j) * y -
        ∑ j ∈ Finset.range (n + 1), bt ^ j * w (n - j) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [this, ← hg]; field_simp

/-- LS, (30.5.11), pp. 1304-1305: with `q(θᵢ) = c/(βJ_{i+1})`, `β(1 + r) = 1` and
`β⁻¹[1 − β(1 − s)] = r + s`,
`[1 − β̃]∑ β̃^j w_{i+1+j} = (1 − β̃^{T−i})y − (r + s)c/q(θᵢ)`. -/
theorem eq_30_5_11 {β r s y c q J Wsum B : ℝ} (hβ0 : 0 < β) (hβ : β * (1 + r) = 1)
    (hb : β * (1 - s) ≠ 1) (hq : 0 < q) (hc : 0 < c)
    (hJ : J = (1 - B) / (1 - β * (1 - s)) * y - Wsum)
    (h5 : q = c / (β * J)) :
    (1 - β * (1 - s)) * Wsum = (1 - B) * y - (r + s) * c / q := by
  have hk : 1 - β * (1 - s) = β * (r + s) := by linear_combination (-1 : ℝ) * hβ
  have hb' : (1 - β * (1 - s)) ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
  have hJ0 : J ≠ 0 := by
    rintro h; rw [h, mul_zero, div_zero] at h5; exact hq.ne' h5
  have : (r + s) * c / q = (1 - β * (1 - s)) * J := by
    rw [h5, hk]; field_simp
  rw [this, hJ]; field_simp; ring

/-- LS, p. 1305 (printed slip after (30.5.11)): `β⁻¹[1 − β(1 − s)] = 1 + r − (1 − s) = r + s`;
the printed middle term `1 − r − (1 − s) = s − r` equals `r + s` only when `r = 0`. -/
theorem ds_slip_30_5_11 {β r s : ℝ} (hβ : β * (1 + r) = 1) :
    β⁻¹ * (1 - β * (1 - s)) = 1 + r - (1 - s) ∧ 1 + r - (1 - s) = r + s ∧
    (1 - r - (1 - s) = r + s ↔ r = 0) := by
  have h1 : β⁻¹ = 1 + r := by rw [inv_eq_of_mul_eq_one_right hβ]
  refine ⟨by rw [h1]; linear_combination (-(1 - s)) * hβ, by ring, ?_⟩
  constructor <;> intro h <;> linarith

/-- LS, (30.5.12), p. 1305: from (30.5.3) and (30.5.8), `Eᵢ − Uᵢ = wᵢ − z − φcθᵢ/(1 − φ) +
β̃(E_{i+1} − U_{i+1})`; solving forward,
`E − U = ∑ β̃^j w − (1 − β̃^{n+1})/(1 − β̃)·z − φc/(1 − φ)·∑ β̃^j θ`. -/
theorem eq_30_5_12 {D w θ : ℕ → ℝ} {z c φ bt : ℝ} (hb : bt ≠ 1)
    (h0 : D 0 = w 0 - z - φ / (1 - φ) * c * θ 0)
    (h : ∀ n, D (n + 1) = w (n + 1) - z - φ / (1 - φ) * c * θ (n + 1) + bt * D n) (n : ℕ) :
    D n = ∑ j ∈ Finset.range (n + 1), bt ^ j * w (n - j) - (1 - bt ^ (n + 1)) / (1 - bt) * z
      - φ / (1 - φ) * c * ∑ j ∈ Finset.range (n + 1), bt ^ j * θ (n - j) := by
  rw [ds_forward (a := fun m ↦ w m - z - φ / (1 - φ) * c * θ m) h0 h n]
  have hb' : (1 - bt) ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
  have hg := geom_sum_mul_neg bt (n + 1)
  have hgs : ∑ j ∈ Finset.range (n + 1), bt ^ j = (1 - bt ^ (n + 1)) / (1 - bt) := by
    rw [eq_div_iff hb', hg]
  rw [← hgs, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- LS, p. 1305: the one-step form of (30.5.12), from (30.5.3) and (30.5.8). -/
theorem ds_EU_step {w z β s c θ φ E E' U U' : ℝ} (h3 : E = w + β * ((1 - s) * E' + s * U'))
    (h8 : U = z + β * U' + φ / (1 - φ) * c * θ) :
    E - U = w - z - φ / (1 - φ) * c * θ + β * (1 - s) * (E' - U') := by
  rw [h3, h8]; ring

/-- LS, (30.5.13), p. 1305: substituting (30.5.10) and (30.5.12) into
`(1 − φ)(E_{i+1} − U_{i+1}) = φJ_{i+1}` gives
`[1 − β̃]∑ β̃^j w = (1 − β̃^{T−i})[φy + (1 − φ)z] + [1 − β̃]φc∑ β̃^j θ`. -/
theorem eq_30_5_13 {y z c φ bt B Wsum Θsum J D : ℝ} (hφ1 : φ < 1) (hb : bt ≠ 1)
    (hJ : J = (1 - B) / (1 - bt) * y - Wsum)
    (hD : D = Wsum - (1 - B) / (1 - bt) * z - φ / (1 - φ) * c * Θsum)
    (h7 : (1 - φ) * D = φ * J) :
    (1 - bt) * Wsum = (1 - B) * (φ * y + (1 - φ) * z) + (1 - bt) * φ * c * Θsum := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  have hb' : (1 - bt) ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
  rw [hJ, hD] at h7
  field_simp at h7
  linear_combination h7

/-- LS, (30.5.14), p. 1305: equating (30.5.11) and (30.5.13),
`[1 − β̃]φc/(1 − φ)·∑ β̃^j θ_{i+1+j} = (1 − β̃^{T−i})[y − z] − (r + s)c/((1 − φ)q(θᵢ))`. -/
theorem eq_30_5_14 {y z c φ bt B Wsum Θsum r s q : ℝ} (hφ1 : φ < 1) (hq : 0 < q)
    (h11 : (1 - bt) * Wsum = (1 - B) * y - (r + s) * c / q)
    (h13 : (1 - bt) * Wsum = (1 - B) * (φ * y + (1 - φ) * z) + (1 - bt) * φ * c * Θsum) :
    (1 - bt) * (φ / (1 - φ)) * c * Θsum = (1 - B) * (y - z) - (r + s) * c / ((1 - φ) * q) := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  have : (1 - B) * y - (r + s) * c / q =
      (1 - B) * (φ * y + (1 - φ) * z) + (1 - bt) * φ * c * Θsum := by rw [← h11, h13]
  have key : (1 - bt) * φ * c * Θsum = (1 - B) * (1 - φ) * (y - z) - (r + s) * c / q := by
    linarith
  have e1 : (1 - bt) * (φ / (1 - φ)) * c * Θsum = ((1 - bt) * φ * c * Θsum) / (1 - φ) := by ring
  have e2 : (1 - B) * (y - z) - (r + s) * c / ((1 - φ) * q) =
      ((1 - B) * (1 - φ) * (y - z) - (r + s) * c / q) / (1 - φ) := by field_simp
  rw [e1, e2, key]

/-- The tightness solving `q(θ) = c/(β(1 − φ)S)` with Cobb–Douglas matching:
`θ = (Aβ(1 − φ)S/c)^{1/α}`. -/
noncomputable def dsTheta (A α β φ c S : ℝ) : ℝ := (A * β * (1 - φ) * S / c) ^ α⁻¹

/-- The equilibrium surplus by time to retirement: `S(0) = S_T = y − z` (as `θ_T = 0`),
`S(n + 1) = y − z − φcθ(n + 1)/(1 − φ) + β(1 − s)S(n)` with `θ(n + 1) = dsTheta(S(n))`
(LS, (30.5.5), (30.5.7), (30.5.9)). -/
noncomputable def dsS (A α β s φ c y z : ℝ) : ℕ → ℝ
  | 0 => y - z
  | n + 1 => y - z - φ / (1 - φ) * c * dsTheta A α β φ c (dsS A α β s φ c y z n)
      + β * (1 - s) * dsS A α β s φ c y z n

/-- The equilibrium tightness by time to retirement: `θ(0) = θ_T = 0`,
`θ(n + 1) = dsTheta(S(n))` (LS, p. 1306). -/
noncomputable def dsTight (A α β s φ c y z : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => dsTheta A α β φ c (dsS A α β s φ c y z n)

/-- For `S > 0`, `dsTheta(S) > 0` solves `q(θ) = c/(β(1 − φ)S)`, and it is the only positive
solution. -/
theorem ds_theta_q {A α β φ c S : ℝ} (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hφ1 : φ < 1)
    (hc : 0 < c) (hS : 0 < S) :
    0 < dsTheta A α β φ c S ∧ cdq A α (dsTheta A α β φ c S) = c / (β * (1 - φ) * S) ∧
    ∀ θ, 0 < θ → cdq A α θ = c / (β * (1 - φ) * S) → θ = dsTheta A α β φ c S := by
  have h1 : 0 < 1 - φ := by linarith
  have hK : 0 < A * β * (1 - φ) * S / c := by positivity
  have hpos : 0 < dsTheta A α β φ c S := Real.rpow_pos_of_pos hK _
  have hq : cdq A α (dsTheta A α β φ c S) = c / (β * (1 - φ) * S) := by
    simp only [cdq, dsTheta]
    rw [Real.rpow_neg (Real.rpow_pos_of_pos hK _).le, Real.rpow_inv_rpow hK.le hα.ne']
    field_simp
  refine ⟨hpos, hq, fun θ hθ h ↦ ?_⟩
  obtain ⟨t, -, ht⟩ := fs_cdq_existsUnique hA hα (by positivity : 0 < c / (β * (1 - φ) * S))
  exact (ht θ ⟨hθ, h⟩).trans (ht _ ⟨hpos, hq⟩).symm

/-- `dsTheta` is strictly increasing in the surplus on `S ≥ 0`. -/
theorem ds_theta_strictMono {A α β φ c : ℝ} (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β)
    (hφ1 : φ < 1) (hc : 0 < c) : StrictMonoOn (dsTheta A α β φ c) (Set.Ici 0) := by
  intro x hx y _ hxy
  have h1 : 0 < 1 - φ := by linarith
  have hk : 0 < A * β * (1 - φ) / c := by positivity
  simp only [dsTheta]
  refine Real.rpow_lt_rpow (by have := Set.mem_Ici.1 hx; positivity) ?_ (inv_pos.2 hα)
  have := mul_lt_mul_of_pos_left hxy hk
  calc A * β * (1 - φ) * x / c = A * β * (1 - φ) / c * x := by ring
    _ < A * β * (1 - φ) / c * y := this
    _ = A * β * (1 - φ) * y / c := by ring

/-- The convexity bound `x^p − y^p ≤ p x^p (x − y)/x` for `0 ≤ y ≤ x`, `x > 0`, `p ≥ 1`. -/
theorem ds_rpow_convex {x y p : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : 0 < x) (hp : 1 ≤ p) :
    x ^ p - y ^ p ≤ p * x ^ p * (x - y) / x := by
  have hs : -1 ≤ y / x - 1 := by have := div_nonneg hy hx.le; linarith
  have h := one_add_mul_self_le_rpow_one_add hs hp
  rw [add_sub_cancel, Real.div_rpow hy hx.le] at h
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  rw [le_div_iff₀ hxp] at h
  rw [le_div_iff₀ hx]
  have : (1 + p * (y / x - 1)) * x ^ p * x = x ^ p * x + p * x ^ p * (y - x) := by
    field_simp
  nlinarith [this]

/-- LS, (30.5.14), p. 1305, **the equilibrium solves it**: if `S(n) > 0`, then `θ(n + 1)` satisfies
`q(θ(n + 1)) = c/(β(1 − φ)S(n))` and
`[1 − β̃]φc/(1 − φ)·∑_{j=0}^{n} β̃^j θ(n − j) =
(1 − β̃^{n+1})(y − z) − (r + s)c/((1 − φ)q(θ(n+1)))`.
-/
theorem ds_eqm_30_5_14 {A α β r s φ c y z : ℝ} (hA : 0 < A) (hα : 0 < α) (hβ0 : 0 < β)
    (hβ : β * (1 + r) = 1) (hφ1 : φ < 1) (hc : 0 < c) (n : ℕ)
    (hS : 0 < dsS A α β s φ c y z n) :
    cdq A α (dsTight A α β s φ c y z (n + 1)) = c / (β * (1 - φ) * dsS A α β s φ c y z n) ∧
    (1 - β * (1 - s)) * (φ / (1 - φ)) * c *
        ∑ j ∈ Finset.range (n + 1), (β * (1 - s)) ^ j * dsTight A α β s φ c y z (n - j) =
      (1 - (β * (1 - s)) ^ (n + 1)) * (y - z) -
        (r + s) * c / ((1 - φ) * cdq A α (dsTight A α β s φ c y z (n + 1))) := by
  obtain ⟨-, hq, -⟩ := ds_theta_q hA hα hβ0 hφ1 hc hS
  have hq' : cdq A α (dsTight A α β s φ c y z (n + 1)) =
      c / (β * (1 - φ) * dsS A α β s φ c y z n) := hq
  refine ⟨hq', ?_⟩
  set bt := β * (1 - s) with hbt
  have h1 : (1 - φ) ≠ 0 := by linarith
  have hk : 1 - bt = β * (r + s) := by rw [hbt]; linear_combination (-1 : ℝ) * hβ
  have hsum := eq_30_5_9_sum (S := dsS A α β s φ c y z) (θ := dsTight A α β s φ c y z)
    (bt := bt) (by simp [dsS, dsTight]) (fun m ↦ rfl) n
  have hg := geom_sum_mul_neg bt (n + 1)
  have e1 : (r + s) * c / ((1 - φ) * cdq A α (dsTight A α β s φ c y z (n + 1))) =
      (1 - bt) * dsS A α β s φ c y z n := by
    rw [hq', hk]; field_simp
  have hsplit : ∑ j ∈ Finset.range (n + 1),
      bt ^ j * (y - z - φ / (1 - φ) * c * dsTight A α β s φ c y z (n - j)) =
      (∑ j ∈ Finset.range (n + 1), bt ^ j) * (y - z) -
        φ / (1 - φ) * c * ∑ j ∈ Finset.range (n + 1), bt ^ j * dsTight A α β s φ c y z (n - j) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e1, hsum, hsplit, ← mul_neg_geom_sum bt (n + 1)]
  ring

/-- LS, p. 1306: given the future tightnesses, (30.5.14) determines `θᵢ > 0` uniquely: any
positive solution equals the recursion's `θ(n + 1)`. -/
theorem ds_eqm_unique {A α β r s φ c y z θ : ℝ} (hA : 0 < A) (hα : 0 < α) (hβ0 : 0 < β)
    (hβ : β * (1 + r) = 1) (hφ1 : φ < 1) (hc : 0 < c) (hrs : 0 < r + s) (n : ℕ)
    (hS : 0 < dsS A α β s φ c y z n) (hθ : 0 < θ)
    (h14 : (1 - β * (1 - s)) * (φ / (1 - φ)) * c *
        ∑ j ∈ Finset.range (n + 1), (β * (1 - s)) ^ j * dsTight A α β s φ c y z (n - j) =
      (1 - (β * (1 - s)) ^ (n + 1)) * (y - z) - (r + s) * c / ((1 - φ) * cdq A α θ)) :
    θ = dsTight A α β s φ c y z (n + 1) := by
  obtain ⟨-, h2⟩ := ds_eqm_30_5_14 (r := r) hA hα hβ0 hβ hφ1 hc n hS
  have e : (r + s) * c / ((1 - φ) * cdq A α θ) =
      (r + s) * c / ((1 - φ) * cdq A α (dsTight A α β s φ c y z (n + 1))) := by linarith
  have h1 : 0 < 1 - φ := by linarith
  have hq1 := (fs_cdq_strict (α := α) hA hθ).2.2
  obtain ⟨hpos, hq, huniq⟩ := ds_theta_q hA hα hβ0 hφ1 hc hS
  have hq2 : 0 < cdq A α (dsTight A α β s φ c y z (n + 1)) := by
    change 0 < cdq A α (dsTheta A α β φ c (dsS A α β s φ c y z n))
    rw [hq]; positivity
  have hK : 0 < (r + s) * c := by positivity
  have hqe : cdq A α θ = cdq A α (dsTight A α β s φ c y z (n + 1)) := by
    rw [div_eq_div_iff (by positivity) (by positivity)] at e
    have := mul_left_cancel₀ hK.ne' e
    nlinarith
  exact huniq θ hθ (hqe.trans hq)

/-- LS, (30.5.15), p. 1306: with `q(θᵢ) = c/(β(1 − φ)S_{i+1})` and the recursion (30.5.9),
`Sᵢ − S_{i+1} = y − z − (r + s + φθᵢq(θᵢ))c/((1 − φ)q(θᵢ))`. -/
theorem eq_30_5_15 {β r s φ y z c θ q S S' : ℝ} (hβ : β * (1 + r) = 1) (hφ1 : φ < 1)
    (hq : 0 < q) (hS' : 0 < S') (h9 : S = y - z - φ / (1 - φ) * c * θ + β * (1 - s) * S')
    (h5 : q = c / (β * (1 - φ) * S')) :
    S - S' = y - z - (r + s + φ * θ * q) * c / ((1 - φ) * q) := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  have hβ0 : β ≠ 0 := by rintro rfl; simp at hβ
  have hc : c = q * (β * (1 - φ) * S') := by
    rw [h5]; field_simp
  have e : (r + s + φ * θ * q) * c / ((1 - φ) * q) = (r + s) * β * S' + φ / (1 - φ) * c * θ := by
    rw [hc]; field_simp
  rw [h9, e]; linear_combination S' * hβ

/-- LS, footnote 18, p. 1305: with an infinite lifespan and constant tightness,
`∑ β̃^j θ = θ/(1 − β̃)` and `β̃^{T−i} → 0`, so (30.5.14) becomes
`[1 − β̃]φc/(1 − φ)·θ/(1 − β̃) = y − z − (r + s)c/((1 − φ)q)`, i.e. (29.3.14). -/
theorem ds_fn18 {bt θ y z r s c φ q : ℝ} (hb0 : 0 ≤ bt) (hb1 : bt < 1) (hφ1 : φ < 1)
    (hq : 0 < q) :
    HasSum (fun j : ℕ ↦ bt ^ j * θ) (θ / (1 - bt)) ∧
    Tendsto (fun n : ℕ ↦ bt ^ n) atTop (𝓝 0) ∧
    ((1 - bt) * (φ / (1 - φ)) * c * (θ / (1 - bt)) = (1 - 0) * (y - z) -
        (r + s) * c / ((1 - φ) * q) ↔
      y - z = (r + s + φ * θ * q) * c / ((1 - φ) * q)) := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  have hb : (1 - bt) ≠ 0 := by linarith
  refine ⟨?_, tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1, ?_⟩
  · have := (hasSum_geometric_of_lt_one hb0 hb1).mul_right θ
    convert this using 1; field_simp
  · constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

/-- The value of unemployment by time to retirement: `U(0) = U_T = z`,
`U(n + 1) = z + βU(n) + φcθ(n + 1)/(1 − φ)` (LS, (30.5.8)). -/
noncomputable def dsU (A α β s φ c y z : ℝ) : ℕ → ℝ
  | 0 => z
  | n + 1 => z + β * dsU A α β s φ c y z n + φ / (1 - φ) * c * dsTight A α β s φ c y z (n + 1)

/-- The wage by time to retirement, read off (30.5.1) with `J = (1 − φ)S`:
`w(0) = y − J(0)`, `w(n + 1) = y − J(n + 1) + β(1 − s)J(n)`. -/
noncomputable def dsWage (A α β s φ c y z : ℝ) : ℕ → ℝ
  | 0 => y - (1 - φ) * dsS A α β s φ c y z 0
  | n + 1 => y - (1 - φ) * dsS A α β s φ c y z (n + 1) +
      β * (1 - s) * ((1 - φ) * dsS A α β s φ c y z n)

/-- LS, pp. 1303-1306, **a block-recursive equilibrium exists.** If the surpluses `S(n)` of the
recursion are positive, then `J = (1 − φ)S`, `U` (`dsU`), `E = U + φS`, the wages `dsWage` and
the tightnesses `θ(n)` satisfy (30.5.1), (30.5.3), (30.5.4), (30.5.5) and (30.5.7) at every age
(at age `T`, with `θ_T = 0` and zero continuation values). All of them are functions of the
parameters only, not of the distribution of workers. -/
theorem ds_equilibrium {A α β s φ c y z : ℝ} (hA : 0 < A) (hα : 0 < α) (hβ0 : 0 < β)
    (hφ1 : φ < 1) (hc : 0 < c) (hS : ∀ n, 0 < dsS A α β s φ c y z n) (n : ℕ) :
    (1 - φ) * dsS A α β s φ c y z 0 = y - dsWage A α β s φ c y z 0 ∧
    dsU A α β s φ c y z 0 + φ * dsS A α β s φ c y z 0 = dsWage A α β s φ c y z 0 ∧
    dsU A α β s φ c y z 0 = z + β * dsTight A α β s φ c y z 0 * 0 ∧
    (1 - φ) * dsS A α β s φ c y z (n + 1) =
      y - dsWage A α β s φ c y z (n + 1) + β * (1 - s) * ((1 - φ) * dsS A α β s φ c y z n) ∧
    dsU A α β s φ c y z (n + 1) + φ * dsS A α β s φ c y z (n + 1) =
      dsWage A α β s φ c y z (n + 1) + β * ((1 - s) *
        (dsU A α β s φ c y z n + φ * dsS A α β s φ c y z n) + s * dsU A α β s φ c y z n) ∧
    dsU A α β s φ c y z (n + 1) = z +
      β * dsTight A α β s φ c y z (n + 1) * cdq A α (dsTight A α β s φ c y z (n + 1)) *
        (dsU A α β s φ c y z n + φ * dsS A α β s φ c y z n) +
      β * (1 - dsTight A α β s φ c y z (n + 1) * cdq A α (dsTight A α β s φ c y z (n + 1))) *
        dsU A α β s φ c y z n ∧
    cdq A α (dsTight A α β s φ c y z (n + 1)) =
      c / (β * ((1 - φ) * dsS A α β s φ c y z n)) := by
  have h1 : (1 - φ) ≠ 0 := by linarith
  have hq : cdq A α (dsTight A α β s φ c y z (n + 1)) =
      c / (β * (1 - φ) * dsS A α β s φ c y z n) :=
    (ds_theta_q hA hα hβ0 hφ1 hc (hS n)).2.1
  have hSn := hS n
  have hSrec : dsS A α β s φ c y z (n + 1) = y - z - φ / (1 - φ) * c *
      dsTight A α β s φ c y z (n + 1) + β * (1 - s) * dsS A α β s φ c y z n := rfl
  have hUrec : dsU A α β s φ c y z (n + 1) = z + β * dsU A α β s φ c y z n +
      φ / (1 - φ) * c * dsTight A α β s φ c y z (n + 1) := rfl
  have hwrec : dsWage A α β s φ c y z (n + 1) = y - (1 - φ) * dsS A α β s φ c y z (n + 1) +
      β * (1 - s) * ((1 - φ) * dsS A α β s φ c y z n) := rfl
  have hS0 : dsS A α β s φ c y z 0 = y - z := rfl
  have hw0 : dsWage A α β s φ c y z 0 = y - (1 - φ) * dsS A α β s φ c y z 0 := rfl
  have hU0 : dsU A α β s φ c y z 0 = z := rfl
  have hθ0 : dsTight A α β s φ c y z 0 = 0 := rfl
  refine ⟨by rw [hw0]; ring, by rw [hw0, hU0, hS0]; ring, by rw [hU0, hθ0]; ring,
    by rw [hwrec]; ring, ?_, ?_, by rw [hq]; ring_nf⟩
  · rw [hwrec, hUrec, hSrec]; field_simp; ring
  · rw [hq, hUrec]; field_simp; ring

/-- LS, §30.5.2, pp. 1306-1307, **corrected.** Let `θ^∞ > 0` be the infinitely-lived tightness,
`y − z = (r + s + φθ^∞q(θ^∞))c/((1 − φ)q(θ^∞))` (29.3.14), and suppose
`φθ^∞q(θ^∞) < α(1 − s)`. Then, with `S^∞ = c/(β(1 − φ)q(θ^∞))`, every `0 < S(n) < S^∞`; the
surplus is strictly decreasing in age (increasing in `n`); every `θᵢ < θ^∞` for `i < T`; and the
tightness and the job-finding rate `θq(θ)` are strictly decreasing in age. -/
theorem ds_monotone {A α β r s φ c y z θinf : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ : β * (1 + r) = 1) (hr : 0 < r) (hs0 : 0 ≤ s) (hs1 : s < 1) (hφ0 : 0 ≤ φ)
    (hφ1 : φ < 1) (hc : 0 < c) (hyz : z < y) (hθinf : 0 < θinf)
    (heq : y - z = (r + s + φ * θinf * cdq A α θinf) * c / ((1 - φ) * cdq A α θinf))
    (hcond : φ * (θinf * cdq A α θinf) < α * (1 - s)) :
    (∀ n, 0 < dsS A α β s φ c y z n ∧
      dsS A α β s φ c y z n < c / (β * (1 - φ) * cdq A α θinf)) ∧
    StrictMono (dsS A α β s φ c y z) ∧
    (∀ n, dsTight A α β s φ c y z (n + 1) < θinf) ∧
    StrictMono (dsTight A α β s φ c y z) ∧
    StrictMono (fun n ↦ olgF A α (dsTight A α β s φ c y z n)) := by
  set S := dsS A α β s φ c y z with hSdef
  set Θ := dsTheta A α β φ c with hΘdef
  have h1φ : 0 < 1 - φ := by linarith
  have hqinf := (fs_cdq_strict (α := α) hA hθinf).2.2
  set Sinf := c / (β * (1 - φ) * cdq A α θinf) with hSinf
  have hSinf0 : 0 < Sinf := by positivity
  have hrs : 0 < r + s := by linarith
  set bt := β * (1 - s) with hbt
  have hk : 1 - bt = β * (r + s) := by rw [hbt]; linear_combination (-1 : ℝ) * hβ
  have hbt0 : 0 < bt := mul_pos hβ0 (by linarith)
  set finf := θinf * cdq A α θinf with hfinf
  -- θ^∞ = Θ(S^∞), and the key identities
  have hθΘ : θinf = Θ Sinf := (ds_theta_q hA hα0 hβ0 hφ1 hc hSinf0).2.2 θinf hθinf (by
    rw [hSinf]; field_simp)
  have hcθ : φ / (1 - φ) * c * θinf = φ * β * finf * Sinf := by
    rw [hSinf, hfinf]; field_simp
  have hyzS : y - z = (1 - bt) * Sinf + φ / (1 - φ) * c * θinf := by
    rw [heq, hk, hSinf]; field_simp
  have hΘmono := ds_theta_strictMono hA hα0 hβ0 hφ1 hc
  have hrec : ∀ n, S (n + 1) = y - z - φ / (1 - φ) * c * Θ (S n) + bt * S n := fun n ↦ rfl
  have hk0 : 0 ≤ φ / (1 - φ) * c := by positivity
  -- one step of the induction
  have step : ∀ x, 0 < x → x < Sinf →
      x < y - z - φ / (1 - φ) * c * Θ x + bt * x ∧
      y - z - φ / (1 - φ) * c * Θ x + bt * x < Sinf := by
    intro x hx hxs
    have hΘlt : Θ x < θinf := by
      rw [hθΘ]; exact hΘmono (Set.mem_Ici.2 hx.le) (Set.mem_Ici.2 hSinf0.le) hxs
    constructor
    · have : 0 < (1 - bt) * (Sinf - x) := mul_pos (by rw [hk]; positivity) (by linarith)
      have : 0 ≤ φ / (1 - φ) * c * (θinf - Θ x) := mul_nonneg hk0 (by linarith)
      nlinarith
    · -- convexity of `Θ`
      have hconv : θinf - Θ x ≤ α⁻¹ * θinf * (Sinf - x) / Sinf := by
        set κ := A * β * (1 - φ) / c with hκ
        have hκ0 : 0 < κ := by positivity
        have e1 : Θ x = (κ * x) ^ α⁻¹ := by simp only [hΘdef, dsTheta, hκ]; ring_nf
        have e2 : θinf = (κ * Sinf) ^ α⁻¹ := by rw [hθΘ]; simp only [hΘdef, dsTheta, hκ]; ring_nf
        have hp : 1 ≤ α⁻¹ := by rw [le_inv_comm₀ one_pos hα0]; simpa using hα1.le
        have := ds_rpow_convex (mul_nonneg hκ0.le hx.le)
          (mul_le_mul_of_nonneg_left hxs.le hκ0.le) (mul_pos hκ0 hSinf0) hp
        rw [e1, e2]
        calc (κ * Sinf) ^ α⁻¹ - (κ * x) ^ α⁻¹ ≤
            α⁻¹ * (κ * Sinf) ^ α⁻¹ * (κ * Sinf - κ * x) / (κ * Sinf) := this
          _ = α⁻¹ * (κ * Sinf) ^ α⁻¹ * (Sinf - x) / Sinf := by field_simp
      have hbound : φ / (1 - φ) * c * (θinf - Θ x) ≤
          φ * β * finf / α * (Sinf - x) := by
        calc φ / (1 - φ) * c * (θinf - Θ x) ≤
            φ / (1 - φ) * c * (α⁻¹ * θinf * (Sinf - x) / Sinf) :=
              mul_le_mul_of_nonneg_left hconv hk0
          _ = (φ / (1 - φ) * c * θinf) / Sinf * α⁻¹ * (Sinf - x) := by
              field_simp
          _ = φ * β * finf / α * (Sinf - x) := by
              rw [hcθ]; field_simp
      have hlt : φ * β * finf / α < bt := by
        rw [div_lt_iff₀ hα0, hbt]
        have := mul_lt_mul_of_pos_left hcond hβ0
        nlinarith
      have hpos : 0 < Sinf - x := by linarith
      have := mul_lt_mul_of_pos_right hlt hpos
      have e3 : Sinf - (y - z - φ / (1 - φ) * c * Θ x + bt * x) =
          bt * (Sinf - x) - φ / (1 - φ) * c * (θinf - Θ x) := by
        rw [hyzS]; ring
      linarith
  -- the base case
  have hbase : 0 < S 0 ∧ S 0 < Sinf := by
    have e : S 0 = y - z := rfl
    refine ⟨by rw [e]; linarith, ?_⟩
    rw [e, hyzS, hcθ]
    have : φ * finf < 1 - s := lt_of_lt_of_le hcond (by nlinarith)
    have : φ * β * finf * Sinf < bt * Sinf := by
      rw [hbt]; nlinarith [mul_lt_mul_of_pos_left this (mul_pos hβ0 hSinf0)]
    nlinarith
  have hbd : ∀ n, 0 < S n ∧ S n < Sinf := by
    intro n
    induction n with
    | zero => exact hbase
    | succ n ih =>
      obtain ⟨a, b⟩ := step (S n) ih.1 ih.2
      rw [hrec n]
      exact ⟨by linarith [ih.1], b⟩
  have hSmono : StrictMono S := strictMono_nat_of_lt_succ fun n ↦ by
    rw [hrec n]; exact (step (S n) (hbd n).1 (hbd n).2).1
  have hθlt : ∀ n, dsTight A α β s φ c y z (n + 1) < θinf := by
    intro n
    change Θ (S n) < θinf
    rw [hθΘ]
    exact hΘmono (Set.mem_Ici.2 (hbd n).1.le) (Set.mem_Ici.2 hSinf0.le) (hbd n).2
  have hθmono : StrictMono (dsTight A α β s φ c y z) := strictMono_nat_of_lt_succ fun n ↦ by
    cases n with
    | zero => exact (ds_theta_q hA hα0 hβ0 hφ1 hc (hbd 0).1).1
    | succ m =>
      change Θ (S m) < Θ (S (m + 1))
      exact hΘmono (Set.mem_Ici.2 (hbd m).1.le) (Set.mem_Ici.2 (hbd (m + 1)).1.le)
        (hSmono (Nat.lt_succ_self m))
  refine ⟨hbd, hSmono, hθlt, hθmono, ?_⟩
  have hθnn : ∀ n, 0 ≤ dsTight A α β s φ c y z n := fun n ↦ by
    cases n with
    | zero => exact le_rfl
    | succ m => exact (ds_theta_q hA hα0 hβ0 hφ1 hc (hbd m).1).1.le
  have hF : ∀ t, 0 ≤ t → olgF A α t = A * t ^ (1 - α) := by
    intro t ht
    rcases ht.lt_or_eq with h | h
    · simp only [olgF, cdq]
      rw [Real.rpow_sub h, Real.rpow_one, Real.rpow_neg h.le]
      field_simp
    · subst h
      simp [olgF, Real.zero_rpow (by linarith : (1 - α) ≠ 0)]
  intro m n hmn
  dsimp only
  rw [hF _ (hθnn m), hF _ (hθnn n)]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (hθnn m) (hθmono hmn) (by linarith)) hA

/-- The infinitely-lived benchmark: if `θ^∞ > 0` solves (29.3.14) and `S^∞ = c/(β(1 − φ)q(θ^∞))`,
then `θ^∞ = dsTheta(S^∞)` and `y − z = (1 − β̃)S^∞ + φcθ^∞/(1 − φ)`, i.e. `S^∞` is a fixed point
of the surplus recursion. -/
theorem ds_inf {A α β r s φ c y z θinf : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hβ0 : 0 < β)
    (hβ : β * (1 + r) = 1) (hφ1 : φ < 1) (hc : 0 < c) (hθinf : 0 < θinf)
    (heq : y - z = (r + s + φ * θinf * cdq A α θinf) * c / ((1 - φ) * cdq A α θinf)) :
    θinf = dsTheta A α β φ c (c / (β * (1 - φ) * cdq A α θinf)) ∧
    y - z = (1 - β * (1 - s)) * (c / (β * (1 - φ) * cdq A α θinf)) +
      φ / (1 - φ) * c * θinf := by
  have h1φ : 0 < 1 - φ := by linarith
  have hqinf := (fs_cdq_strict (α := α) hA hθinf).2.2
  have hS0 : 0 < c / (β * (1 - φ) * cdq A α θinf) := by positivity
  refine ⟨(ds_theta_q hA hα0 hβ0 hφ1 hc hS0).2.2 θinf hθinf (by field_simp), ?_⟩
  have hk : 1 - β * (1 - s) = β * (r + s) := by linear_combination (-1 : ℝ) * hβ
  rw [heq, hk]; field_simp

/-- LS, pp. 1306-1307: under the hypotheses of `ds_monotone`, young workers' experiences
resemble those of infinitely-lived workers: as the time to retirement grows, the surplus tends
to `S^∞` and the tightness to the infinitely-lived `θ^∞`. -/
theorem ds_tendsto {A α β r s φ c y z θinf : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ : β * (1 + r) = 1) (hr : 0 < r) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hc : 0 < c) (hyz : z < y) (hθinf : 0 < θinf)
    (heq : y - z = (r + s + φ * θinf * cdq A α θinf) * c / ((1 - φ) * cdq A α θinf))
    (hcond : φ * (θinf * cdq A α θinf) < α * (1 - s)) :
    Tendsto (dsS A α β s φ c y z) atTop (𝓝 (c / (β * (1 - φ) * cdq A α θinf))) ∧
    Tendsto (dsTight A α β s φ c y z) atTop (𝓝 θinf) := by
  obtain ⟨hbd, hmono, -, -, -⟩ :=
    ds_monotone hA hα0 hα1 hβ0 hβ hr hs0 hs1 hφ0 hφ1 hc hyz hθinf heq hcond
  obtain ⟨hθΘ, hyzS⟩ := ds_inf (s := s) hA hα0 hβ0 hβ hφ1 hc hθinf heq
  set S := dsS A α β s φ c y z with hSdef
  set Θ := dsTheta A α β φ c with hΘdef
  set Sinf := c / (β * (1 - φ) * cdq A α θinf) with hSinf
  set bt := β * (1 - s) with hbt
  have h1φ : 0 < 1 - φ := by linarith
  have hk : 1 - bt = β * (r + s) := by rw [hbt]; linear_combination (-1 : ℝ) * hβ
  have hrs : 0 < r + s := by linarith
  have hbdd : BddAbove (Set.range S) := ⟨Sinf, by rintro _ ⟨n, rfl⟩; exact (hbd n).2.le⟩
  have hL := tendsto_atTop_ciSup hmono.monotone hbdd
  set L := ⨆ n, S n with hLdef
  have hLle : L ≤ Sinf := ciSup_le fun n ↦ (hbd n).2.le
  have hL0 : 0 < L := lt_of_lt_of_le (hbd 0).1 (le_ciSup hbdd 0)
  have hΘc : ContinuousAt Θ L := by
    have e : Θ = fun x ↦ (A * β * (1 - φ) * x / c) ^ α⁻¹ := rfl
    rw [e]
    exact (Real.continuousAt_rpow_const _ _ (Or.inr (inv_pos.2 hα0).le)).comp
      (f := fun x ↦ A * β * (1 - φ) * x / c) (by fun_prop)
  have hF : Tendsto (fun n ↦ y - z - φ / (1 - φ) * c * Θ (S n) + bt * S n) atTop
      (𝓝 (y - z - φ / (1 - φ) * c * Θ L + bt * L)) :=
    ((tendsto_const_nhds.sub (tendsto_const_nhds.mul (hΘc.tendsto.comp hL))).add
      (tendsto_const_nhds.mul hL))
  have hshift : Tendsto (fun n ↦ S (n + 1)) atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).2 hL
  have hfix : y - z - φ / (1 - φ) * c * Θ L + bt * L = L :=
    tendsto_nhds_unique (hF.congr fun n ↦ rfl) hshift
  have hΘmono := ds_theta_strictMono hA hα0 hβ0 hφ1 hc
  have hLeq : L = Sinf := by
    by_contra hne
    have hlt : L < Sinf := lt_of_le_of_ne hLle hne
    have hΘlt : Θ L < θinf := by
      rw [hθΘ]; exact hΘmono (Set.mem_Ici.2 hL0.le) (Set.mem_Ici.2 (hL0.trans hlt).le) hlt
    have : 0 < (1 - bt) * (Sinf - L) := mul_pos (by rw [hk]; positivity) (by linarith)
    have : 0 ≤ φ / (1 - φ) * c * (θinf - Θ L) :=
      mul_nonneg (by positivity) (by linarith)
    have e : y - z - φ / (1 - φ) * c * Θ L + bt * L - L =
        (1 - bt) * (Sinf - L) + φ / (1 - φ) * c * (θinf - Θ L) := by rw [hyzS]; ring
    linarith
  rw [hLeq] at hL hΘc
  refine ⟨hL, ?_⟩
  have h2 : Tendsto (fun n ↦ dsTight A α β s φ c y z (n + 1)) atTop (𝓝 θinf) := by
    rw [hθΘ]; exact (hΘc.tendsto.comp hL).congr fun n ↦ rfl
  exact (tendsto_add_atTop_iff_nat 1).1 h2

/-- LS, §30.5.2: an instance of the hypotheses of `ds_monotone`: `α = φ = 1/2`, `A = 1`,
`r = 1` (`β = 1/2`), `s = 1/4`, `c = 1`, `y = 3/2`, `z = 0`; the infinitely-lived tightness is
`θ^∞ = 1/4` (`q = 2`, job-finding rate `1/2`) and `φθ^∞q = 1/4 < α(1 − s) = 3/8`. -/
theorem ds_instance :
    cdq 1 (1 / 2) (1 / 4) = 2 ∧
    (3 / 2 : ℝ) - 0 = (1 + 1 / 4 + 1 / 2 * (1 / 4) * cdq 1 (1 / 2) (1 / 4)) * 1 /
      ((1 - 1 / 2) * cdq 1 (1 / 2) (1 / 4)) ∧
    (1 / 2 : ℝ) * (1 / 4 * cdq 1 (1 / 2) (1 / 4)) < 1 / 2 * (1 - 1 / 4) ∧
    StrictMono (dsTight 1 (1 / 2) (1 / 2) (1 / 4) (1 / 2) 1 (3 / 2) 0) := by
  have hq : cdq 1 (1 / 2) (1 / 4) = 2 := by
    simp only [cdq, one_mul]
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  refine ⟨hq, by rw [hq]; norm_num, by rw [hq]; norm_num, ?_⟩
  exact (ds_monotone (r := 1) (θinf := 1 / 4) one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos
    (by norm_num) (by norm_num) (by rw [hq]; norm_num) (by rw [hq]; norm_num)).2.2.2.1

/-- LS, pp. 1306-1307, **counterexample to the unqualified claims.** With `α = 1/2`, `A = 1`,
`β = 1/2` (`r = 1`), `s = 1/2`, `φ = 3/4`, `c = 1/8`, `y = 1`, `z = 0`, the recursion gives
`S_T = 1`, `θ_{T−1} = 1` (job-finding probability `1`), `S_{T−1} = 7/8` and
`θ_{T−2} = 49/64`: the surplus *rises* from age `T − 1` to `T`, and tightness and the job-finding
rate *rise* from age `T − 2` to `T − 1`. -/
theorem ds_counterexample :
    dsS 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 0 = 1 ∧
    dsTight 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 1 = 1 ∧
    olgF 1 (1 / 2) (dsTight 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 1) = 1 ∧
    dsS 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 1 = 7 / 8 ∧
    dsTight 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 2 = 49 / 64 ∧
    dsS 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 1 <
      dsS 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 0 ∧
    dsTight 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 2 <
      dsTight 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 1 ∧
    olgF 1 (1 / 2) (dsTight 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 2) <
      olgF 1 (1 / 2) (dsTight 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 1) := by
  have e2 : ((1 : ℝ) / 2)⁻¹ = ((2 : ℕ) : ℝ) := by norm_num
  have hS0 : dsS 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 0 = 1 := by
    simp only [dsS]; norm_num
  have hT1 : dsTight 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 1 = 1 := by
    simp only [dsTight, dsTheta, hS0]
    rw [e2, Real.rpow_natCast]; norm_num
  have hS1 : dsS 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 1 = 7 / 8 := by
    have : dsS 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 1 = 1 - 0 -
        3 / 4 / (1 - 3 / 4) * (1 / 8) * dsTight 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 1 +
        1 / 2 * (1 - 1 / 2) * dsS 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 0 := rfl
    rw [this, hT1, hS0]; norm_num
  have hT2 : dsTight 1 (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 8) 1 0 2 = 49 / 64 := by
    simp only [dsTight, dsTheta, hS1]
    rw [e2, Real.rpow_natCast]; norm_num
  have hF : ∀ t : ℝ, 0 < t → olgF 1 (1 / 2) t = t ^ (1 / 2 : ℝ) := by
    intro t ht
    simp only [olgF, cdq, one_mul]
    have hp : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
    rw [Real.rpow_neg ht.le, eq_comm, eq_mul_inv_iff_mul_eq₀ hp.ne', ← Real.rpow_add ht]
    norm_num
  refine ⟨hS0, hT1, ?_, hS1, hT2, by rw [hS0, hS1]; norm_num, by rw [hT1, hT2]; norm_num, ?_⟩
  · rw [hT1]; simp [olgF, cdq]
  · rw [hT1, hT2, hF _ (by norm_num), hF _ one_pos, Real.one_rpow]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

/-- The steady-state unemployment rates (30.5.16) by age: `u(0) = u₁ = 1` and
`u(n + 1) = [1 − f(n)]u(n) + s[1 − u(n)]`, with `f(n)` the job-finding probability at age
`n + 1`. -/
noncomputable def dsUnemp (s : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (1 - f n) * dsUnemp s f n + s * (1 - dsUnemp s f n)

/-- LS, (30.5.16), p. 1309: with job-finding probabilities and `s` in `[0, 1]`, every
steady-state unemployment rate is in `[0, 1]`; the rates are computed after, and independently
of, the block-recursive values. -/
theorem eq_30_5_16 {s : ℝ} {f : ℕ → ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (n : ℕ) : 0 ≤ dsUnemp s f n ∧ dsUnemp s f n ≤ 1 := by
  induction n with
  | zero => simp [dsUnemp]
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    obtain ⟨f0, f1⟩ := hf n
    simp only [dsUnemp]
    constructor
    · have := mul_nonneg (by linarith : 0 ≤ 1 - f n) h0
      have := mul_nonneg hs0 (by linarith : 0 ≤ 1 - dsUnemp s f n)
      linarith
    · nlinarith

end LS.MatchingMechanics
