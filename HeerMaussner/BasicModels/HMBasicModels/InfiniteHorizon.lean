/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMBasicModels.FiniteHorizon
import DeterministicApplications.OneSectorGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The deterministic infinite-horizon Ramsey model

HM, §1.3.1–1.3.3, pp. 9–16.

* **Recursive utility** (1.7)–(1.8): iterating `U_t = u(C_t) + βU_{t+1}` gives
  `U_t = ∑_{s<n} βˢu(C_{t+s}) + βⁿU_{t+n}` (`eq_1_8_finite`), hence (1.8) when `βⁿU_{t+n} → 0`
  (`eq_1_8`). If the one-period utilities are nonnegative and grow by a factor `g` with
  `βg < 1`, the sum is finite (`eq_1_8_summable`).
* **Boundedness of capital** (1.10): for `f(K) = K^α`, `K ≤ K^α ⇔ K ≤ 1`, so `K̄ = 1`
  (`eq_1_10`); in general every admissible sequence is bounded by `max{K̄, K₀}` and consumption
  by `f(max{K̄, K₀})` (`ih_capital_bounded`); with zero consumption capital tends to `K̄ = 1`
  (`fig_1_1_converges`, Figure 1.1).
* **Euler equation** (1.11) ⇒ (1.13) (`eq_1_13`), and transversality (1.14) is necessary
  (`eq_1_14_necessary`) and, together with (1.13), sufficient (`eq_1_13_eq_1_14_iff`), from the
  growth model of `Extensions/EulerTransversality`.
* **Dynamic programming**: properties 1)–3) of `v` and `h` (`ih_bellman_properties`, from SLP
  Exercise 5.1 in `RecursiveMethods/DeterministicApplications`): the Bellman equation (1.16) has
  a unique bounded continuous solution, strictly increasing and strictly concave, with a
  continuous policy, and value function iteration from any `v₀` (in particular `v₀ = 0`)
  converges at rate `βⁿ`. The envelope condition (1.18) (`eq_1_18`) and the Euler equation from
  dynamic programming (`ih_euler_from_dp`), p. 16.

Departure: (1.10) is stated with `f` weakly below the 45° line at `K̄` (`f(K̄) ≤ K̄`), which
follows from (1.10) by continuity and is needed for the bound `max{K̄, K₀}`.
-/

namespace HM.BasicModels

open Filter Topology

/-- HM, (1.7)–(1.8), p. 10: iterating the recursive definition `U_t = u(C_t) + βU_{t+1}`
`n` times gives `U_t = ∑_{s<n} βˢ u(C_{t+s}) + βⁿ U_{t+n}`. -/
theorem eq_1_8_finite {u : ℝ → ℝ} {β : ℝ} {C U : ℕ → ℝ}
    (h17 : ∀ t, U t = u (C t) + β * U (t + 1)) (t n : ℕ) :
    U t = ∑ s ∈ Finset.range n, β ^ s * u (C (t + s)) + β ^ n * U (t + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, Finset.sum_range_succ, h17 (t + n), pow_succ, ← add_assoc t n 1]
    ring

/-- HM, (1.8), p. 10: if `βⁿU_{t+n} → 0` (e.g. `U` bounded and `0 ≤ β < 1`), the partial sums
of `∑ βˢ u(C_{t+s})` converge to `U_t`, i.e. `U_t = ∑_{s=0}^∞ βˢ u(C_{t+s})`. -/
theorem eq_1_8 {u : ℝ → ℝ} {β : ℝ} {C U : ℕ → ℝ} (h17 : ∀ t, U t = u (C t) + β * U (t + 1))
    (t : ℕ) (hlim : Tendsto (fun n => β ^ n * U (t + n)) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ s ∈ Finset.range n, β ^ s * u (C (t + s))) atTop (𝓝 (U t)) := by
  have h : Tendsto (fun n => U t - β ^ n * U (t + n)) atTop (𝓝 (U t - 0)) :=
    tendsto_const_nhds.sub hlim
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  rw [eq_1_8_finite h17 t n]
  ring

/-- HM, p. 11: the sum (1.8) is finite if the one-period utilities are nonnegative and their
growth factor `g_u = u(C_{t+s+1})/u(C_{t+s})` is at most `g` with `βg < 1`. -/
theorem eq_1_8_summable {a : ℕ → ℝ} {β g : ℝ} (hβ : 0 ≤ β) (hg : 0 ≤ g) (hβg : β * g < 1)
    (ha : ∀ s, 0 ≤ a s) (hgrow : ∀ s, a (s + 1) ≤ g * a s) :
    Summable fun s => β ^ s * a s := by
  have hbound : ∀ s, a s ≤ g ^ s * a 0 := fun s => by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ]
      calc a (s + 1) ≤ g * a s := hgrow s
        _ ≤ g * (g ^ s * a 0) := mul_le_mul_of_nonneg_left ih hg
        _ = g ^ s * g * a 0 := by ring
  refine Summable.of_nonneg_of_le (fun s => mul_nonneg (pow_nonneg hβ s) (ha s))
    (fun s => ?_) ((summable_geometric_of_lt_one (mul_nonneg hβ hg) hβg).mul_right (a 0))
  calc β ^ s * a s ≤ β ^ s * (g ^ s * a 0) := mul_le_mul_of_nonneg_left (hbound s)
        (pow_nonneg hβ s)
    _ = (β * g) ^ s * a 0 := by rw [mul_pow]; ring

/-- HM, (1.10), p. 11: for `f(K) = K^α`, `α < 1` (the book has `0 < α < 1`), and `K > 0`,
`K ≤ K^α` iff `K ≤ 1`; so the maximal sustainable capital stock is
`K̄ = 1^{1/(α−1)} = 1`, and `K^α < K` for `K > 1`. -/
theorem eq_1_10 {α : ℝ} (hα1 : α < 1) :
    (∀ K : ℝ, 0 < K → (K ≤ K ^ α ↔ K ≤ 1)) ∧ (1 : ℝ) ^ (1 / (α - 1)) = 1 ∧
      ∀ K : ℝ, 1 < K → K ^ α < K := by
  have hlt : ∀ K : ℝ, 1 < K → K ^ α < K := fun K hK => by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hK hα1
  refine ⟨fun K hK => ⟨fun h => ?_, fun h => ?_⟩, Real.one_rpow _, hlt⟩
  · by_contra h'
    exact absurd h (not_le.2 (hlt K (lt_of_not_ge h')))
  · simpa using Real.rpow_le_rpow_of_exponent_ge hK h hα1.le

/-- HM, p. 11: under (1.10) (`f(K) < K` for `K > K̄`, and `f(K̄) ≤ K̄`) with `f` monotone,
every admissible sequence `0 ≤ K_{t+1} ≤ f(K_t)` is bounded by `K_max = max{K̄, K₀}`, and
consumption `C_t ≤ f(K_t) − K_{t+1}` never exceeds `f(K_max)`. -/
theorem ih_capital_bounded {f : ℝ → ℝ} {Kbar : ℝ} (hf : MonotoneOn f (Set.Ici 0))
    (hKbar : 0 ≤ Kbar) (h110 : ∀ K, Kbar < K → f K < K) (hfK : f Kbar ≤ Kbar) {K C : ℕ → ℝ}
    (hK0 : 0 ≤ K 0) (hK : ∀ t, 0 ≤ K (t + 1)) (hC : ∀ t, 0 ≤ C t)
    (hres : ∀ t, K (t + 1) + C t ≤ f (K t)) :
    ∀ t, K t ≤ max Kbar (K 0) ∧ C t ≤ f (max Kbar (K 0)) := by
  set M := max Kbar (K 0)
  have hM0 : 0 ≤ M := le_max_of_le_left hKbar
  have hfM : f M ≤ M := by
    rcases (le_max_left Kbar (K 0)).lt_or_eq with h | h
    · exact (h110 M h).le
    · have hMK : M = Kbar := h.symm
      rw [hMK]; exact hfK
  have hKnn : ∀ t, 0 ≤ K t := fun t => by
    rcases t with _ | t
    · exact hK0
    · exact hK t
  have hKb : ∀ t, K t ≤ M := fun t => by
    induction t with
    | zero => exact le_max_right _ _
    | succ t ih =>
      have := hf (hKnn t) hM0 ih
      linarith [hres t, hC t]
  exact fun t => ⟨hKb t, by linarith [hres t, hK t, hf (hKnn t) hM0 (hKb t)]⟩

/-- HM, Figure 1.1, p. 12: with `f(K) = K^α` and zero consumption, `K_{t+1} = K_t^α` converges
to `K̄ = 1` from any `K₀ > 0`. -/
theorem fig_1_1_converges {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {K : ℕ → ℝ} (hK0 : 0 < K 0)
    (hK : ∀ t, K (t + 1) = K t ^ α) : Tendsto K atTop (𝓝 1) := by
  have hpos : ∀ t, 0 < K t := fun t => by
    induction t with
    | zero => exact hK0
    | succ t ih => rw [hK]; exact Real.rpow_pos_of_pos ih _
  have hlog : ∀ t, Real.log (K t) = α ^ t * Real.log (K 0) := fun t => by
    induction t with
    | zero => simp
    | succ t ih => rw [hK, Real.log_rpow (hpos t), ih, pow_succ]; ring
  have h1 : Tendsto (fun t => α ^ t * Real.log (K 0)) atTop (𝓝 (0 * Real.log (K 0))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1).mul_const _
  rw [zero_mul] at h1
  have h2 : Tendsto (fun t => Real.exp (Real.log (K t))) atTop (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp (h1.congr fun t => (hlog t).symm)
  rw [Real.exp_zero] at h2
  exact h2.congr fun t => Real.exp_log (hpos t)

/-- HM, (1.11) ⇒ (1.13), p. 13. If `C_t > 0` and `K_{t+1} > 0` (so `µ_t = ω_{t+1} = 0` by
(1.11d)–(1.11e)), `u′ > 0`, and the multipliers satisfy (1.11a)–(1.11c) at every date, then the
resource constraint binds, `C_t = f(K_t) − K_{t+1}`, and the Euler equation (1.13)
`u′(f(K_t) − K_{t+1}) / u′(f(K_{t+1}) − K_{t+2}) − βf′(K_{t+1}) = 0` holds. -/
theorem eq_1_13 {u' f f' : ℝ → ℝ} {β : ℝ} {C K lam μ ω : ℕ → ℝ} (hC : ∀ t, 0 < C t)
    (hK : ∀ t, 0 < K (t + 1)) (hu' : ∀ t, 0 < u' (C t))
    (h11a : ∀ t, u' (C t) = lam t - μ t) (h11b : ∀ t, lam t = β * lam (t + 1) * f' (K (t + 1))
      + ω (t + 1)) (h11c : ∀ t, 0 = lam t * (f (K t) - C t - K (t + 1)))
    (h11d : ∀ t, 0 = μ t * C t) (h11e : ∀ t, 0 = ω (t + 1) * K (t + 1)) :
    (∀ t, C t = f (K t) - K (t + 1)) ∧
      ∀ t, u' (f (K t) - K (t + 1)) / u' (f (K (t + 1)) - K (t + 2)) - β * f' (K (t + 1)) = 0 := by
  have hμ : ∀ t, μ t = 0 := fun t => by
    rcases mul_eq_zero.1 (h11d t).symm with h | h
    · exact h
    · exact absurd h (hC t).ne'
  have hω : ∀ t, ω (t + 1) = 0 := fun t => by
    rcases mul_eq_zero.1 (h11e t).symm with h | h
    · exact h
    · exact absurd h (hK t).ne'
  have hlam : ∀ t, lam t = u' (C t) := fun t => by rw [h11a, hμ, sub_zero]
  have hbind : ∀ t, C t = f (K t) - K (t + 1) := fun t => by
    rcases mul_eq_zero.1 (h11c t).symm with h | h
    · exact absurd h (by rw [hlam]; exact (hu' t).ne')
    · linarith
  refine ⟨hbind, fun t => ?_⟩
  rw [← hbind, ← hbind, div_sub' (hu' (t + 1)).ne', div_eq_zero_iff]
  left
  have := h11b t
  rw [hω, add_zero, hlam, hlam] at this
  linarith

/-- HM, (1.14), p. 13: **the transversality condition is necessary** in the Ramsey model (1.9)
(Kamihigashi): for `β < 1`, `f(0) ≥ 0`, an optimal feasible path with finite lifetime utility has
`βˢλ_{t+s}K_{t+s+1} → 0`, where `λ_{t+s} = u′(C_{t+s})` by (1.11a). From
`Extensions/EulerTransversality`. -/
theorem eq_1_14_necessary (M : DPExtensions.EulerTransversality.GrowthModel) (hβ1 : M.β < 1)
    (hf0 : 0 ≤ M.f 0) {ks : ℕ → ℝ} (hks : ∀ t, (ks t, ks (t + 1)) ∈ M.G)
    (hopt : DPExtensions.EulerTransversality.CatchingUp M.G M.F M.β ks)
    (hsum : Summable fun t => M.β ^ t * M.u (M.c ks t)) {lam : ℕ → ℝ}
    (hdu : ∀ t, HasDerivAt M.u (lam t) (M.c ks t)) (hdu0 : ∀ t, 0 ≤ lam t) :
    Tendsto (fun s => M.β ^ s * lam s * ks (s + 1)) atTop (𝓝 0) :=
  M.growth_tvc_necessary hβ1 hf0 hks hopt hsum hdu hdu0

/-- HM, (1.13)–(1.14), p. 13: in the Ramsey model (1.9) with concave `u`, `f`, a feasible path
with finite lifetime utility satisfying the Euler equation (1.13) (in the form
`u′(C_t) = βu′(C_{t+1})f′(K_{t+1})`) is optimal **iff** it satisfies the transversality
condition, so (1.13), `K_t` and (1.14) determine the optimal path. From
`Extensions/EulerTransversality`. -/
theorem eq_1_13_eq_1_14_iff (M : DPExtensions.EulerTransversality.GrowthModel) (hβ1 : M.β < 1)
    (hf0 : 0 ≤ M.f 0) {ks : ℕ → ℝ} (hks : ∀ t, (ks t, ks (t + 1)) ∈ M.G)
    (hsum : Summable fun t => M.β ^ t * M.u (M.c ks t)) {du df : ℕ → ℝ}
    (hdu : ∀ t, HasDerivAt M.u (du t) (M.c ks t)) (hdf : ∀ t, HasDerivAt M.f (df t) (ks t))
    (hdu0 : ∀ t, 0 ≤ du t) (hdf0 : ∀ t, 0 ≤ df t)
    (heuler : ∀ t, du t = M.β * du (t + 1) * df (t + 1)) :
    DPExtensions.EulerTransversality.CatchingUp M.G M.F M.β ks ↔
      Tendsto (fun t => M.β ^ t * (du t * df t * ks t)) atTop (𝓝 0) :=
  M.optimal_iff_tvc hβ1 hf0 hks hsum hdu hdf hdu0 hdf0 heuler

open StokeyLucasPrescott.DeterministicApplications BoundedContinuousFunction in
/-- HM, §1.3.3, p. 15, properties 1)–3) (cited from SLP, proved in
`RecursiveMethods/DeterministicApplications`, Exercise 5.1): with `u` continuous, strictly
increasing and strictly concave, `f` continuous, strictly increasing and strictly concave,
`f(0) = 0` and a maximal sustainable stock `K̄` (on `[0, K̄]`), the Bellman equation (1.16) has a
unique bounded continuous solution `v`; it is strictly increasing and strictly concave, the
policy `h` is a continuous function, and value function iteration from any `v₀` converges to
`v`, with `‖vₙ − v‖ ≤ βⁿ‖v₀ − v‖` (in particular from `v₀ = 0`). -/
theorem ih_bellman_properties {u f : ℝ → ℝ} {β Kbar : ℝ} [Nonempty (Set.Icc (0 : ℝ) Kbar)]
    (h : GrowthHyp u f β Kbar) (hu : StrictConcaveOn ℝ (Set.Ici 0) u)
    (hf : StrictConcaveOn ℝ (Set.Ici 0) f) :
    ∃ v : Set.Icc (0 : ℝ) Kbar →ᵇ ℝ,
      bellman (growth_assumption43 h) (growth_assumption44 h) v = v ∧
      (∀ w, bellman (growth_assumption43 h) (growth_assumption44 h) w = w → w = v) ∧
      StrictMono v ∧ IsStrictConcaveS (convex_Icc 0 Kbar) v ∧
      Continuous (argmaxFn (growthΓ f Kbar) (obj (growthF u f Kbar) β v)) ∧
      ∀ v₀ : Set.Icc (0 : ℝ) Kbar →ᵇ ℝ,
        Tendsto (fun n => (bellman (growth_assumption43 h) (growth_assumption44 h))^[n] v₀)
          atTop (𝓝 v) := by
  obtain ⟨v, hv, huniq, -, hmono, -⟩ := ex_5_1ab h
  obtain ⟨hconc, -, hcont⟩ := ex_5_1c h hu hf hv
  obtain ⟨w, hw, -, hrate, -⟩ := theorem_4_6 (growth_assumption43 h) (growth_assumption44 h)
  have hwv : w = v := huniq w hw
  subst hwv
  refine ⟨w, hv, huniq, hmono, hconc, hcont, fun v₀ => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (hrate v₀) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.β_pos.le h.β_lt).mul_const (dist v₀ w)

/-- HM, (1.17)–(1.18), p. 16: **the envelope condition.** If `v(K) = u(f(K) − h(K)) + βv(h(K))`
near `K` (the Bellman equation (1.16) as an identity), all functions are differentiable, and the
first-order condition (1.17) `u′(f(K) − h(K)) = βv′(h(K))` holds, then
`v′(K) = u′(C)f′(K)` with `C = f(K) − h(K)`. -/
theorem eq_1_18 {u v f h : ℝ → ℝ} {u' f' h' v'K v'h β K : ℝ}
    (hid : ∀ᶠ x in 𝓝 K, v x = u (f x - h x) + β * v (h x))
    (hv : HasDerivAt v v'K K) (hu : HasDerivAt u u' (f K - h K)) (hf : HasDerivAt f f' K)
    (hh : HasDerivAt h h' K) (hvh : HasDerivAt v v'h (h K)) (h117 : u' = β * v'h) :
    v'K = u' * f' := by
  have hR : HasDerivAt (fun x => u (f x - h x) + β * v (h x))
      (u' * (f' - h') + β * (v'h * h')) K :=
    (hu.comp K (hf.sub hh)).add ((hvh.comp K hh).const_mul β)
  have := hv.unique (hR.congr_of_eventuallyEq hid)
  rw [this, h117]
  ring

/-- HM, p. 16: **the Euler equation from dynamic programming.** If (1.17) holds at `K`
(`u′(f(K) − K′) = βv′(K′)`) and the envelope condition (1.18) holds at `K′`
(`v′(K′) = u′(f(K′) − K″)f′(K′)`), then `1 = β u′(f(K′) − K″)/u′(f(K) − K′) · f′(K′)`, which is
(1.13). -/
theorem ih_euler_from_dp {u' f f' v' : ℝ → ℝ} {β K K' K'' : ℝ}
    (hpos : 0 < u' (f K - K')) (h117 : u' (f K - K') = β * v' K')
    (h118 : v' K' = u' (f K' - K'') * f' K') :
    1 = β * (u' (f K' - K'') / u' (f K - K')) * f' K' := by
  rw [h118] at h117
  field_simp
  linarith

end HM.BasicModels
