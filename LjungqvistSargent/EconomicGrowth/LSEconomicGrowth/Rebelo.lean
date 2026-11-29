/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSEconomicGrowth.Romer1987

/-!
# A "core" of capital goods: Rebelo (1991)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th edition, §15.7.1 (pp. 648–650):
`C_t = L^{1−α}(φ_tK_t)^α`, `I_t = A(1 − φ_t)K_t`, `K_{t+1} = (1 − δ)K_t + I_t` (15.7.1).

* The rental rate (15.7.2) (`eq_15_7_2`); capital growth `1 + ρ(φ)` (15.7.3) (`eq_15_7_3`);
  price and consumption growth (15.7.4a,b) (`eq_15_7_4`); the equilibrium condition (15.7.7)
  `[1 + ρ]^{1−α(1−σ)} = β(1 − δ + A)` (`eq_15_7_7`).
* Growth is positive iff `β(1 − δ + A) > 1` (`eq_15_7_8a`; the book's `≥ 1` gives nonnegative
  growth); finite utility is equivalent to (15.7.8b) `β(1 − δ + A)^{α(1−σ)} < 1`
  (`eq_15_7_8b`).
* Under (15.7.8) and `0 < δ ≤ 1` there is a unique equilibrium `φ ∈ (0, 1)`
  (`rebelo_unique_phi`).
* **Social efficiency** (p. 650): the balanced path is catching-up optimal for the planner
  `max ∑βᵗu(L^{1−α}s_t^α)`, `s_t = ((1 − δ + A)K_t − K_{t+1})/A` (`rebelo_bgp_optimal`).

Departure: at `φ = 1` the left side of (15.7.7) is `(1 − δ)^{1−α(1−σ)}`, strictly below the
right side only if `δ > 0` or `β(1 − δ + A) > 1`; we assume `δ > 0`.
-/

namespace LS.EconomicGrowth

open Filter Topology

/-- LS, (15.7.2), p. 649: the marginal product of capital in the consumption sector is
`αL^{1−α}(φK)^{α−1}`; equating it to `pA` gives the relative price `p = αL^{1−α}(φK)^{α−1}/A`. -/
theorem eq_15_7_2 {α L φ K A p : ℝ} (hφK : 0 < φ * K) (hA : 0 < A) :
    HasDerivAt (fun s => L ^ (1 - α) * s ^ α) (α * L ^ (1 - α) * (φ * K) ^ (α - 1)) (φ * K) ∧
      (α * L ^ (1 - α) * (φ * K) ^ (α - 1) = p * A ↔
        p = α * L ^ (1 - α) * (φ * K) ^ (α - 1) / A) := by
  refine ⟨?_, ?_⟩
  · convert (Real.hasDerivAt_rpow_const (p := α) (Or.inl hφK.ne')).const_mul (L ^ (1 - α))
      using 1
    ring
  · rw [eq_div_iff hA.ne']
    constructor <;> intro h <;> linarith

/-- LS, (15.7.3), p. 649: `K_{t+1}/K_t = (1 − δ) + A(1 − φ) ≡ 1 + ρ(φ)`. -/
theorem eq_15_7_3 {δ A φ K K' : ℝ} (hK : 0 < K) (h : K' = (1 - δ) * K + A * (1 - φ) * K) :
    K' / K = (1 - δ) + A * (1 - φ) := by
  rw [h]; field_simp

/-- LS, (15.7.4), p. 649: with `K_{t+1} = (1 + ρ)K_t`, constant `φ` and `p_t` from (15.7.2),
`p_{t+1}/p_t = (1 + ρ)^{α−1}` (15.7.4a), `C_{t+1}/C_t = (1 + ρ)^α`, and
`p_{t+1}K_{t+1}/(p_tK_t) = (1 + ρ)^α` (15.7.4b). -/
theorem eq_15_7_4 {α L φ K A g : ℝ} (hα : 0 < α) (hφ : 0 < φ) (hK : 0 < K) (hg : 0 < g) (hA : 0 < A)
    (hL : 0 < L) :
    let p : ℝ → ℝ := fun K => α * L ^ (1 - α) * (φ * K) ^ (α - 1) / A
    let C : ℝ → ℝ := fun K => L ^ (1 - α) * (φ * K) ^ α
    p (g * K) / p K = g ^ (α - 1) ∧ C (g * K) / C K = g ^ α ∧
      p (g * K) * (g * K) / (p K * K) = g ^ α := by
  intro p C
  have hφK : 0 < φ * K := mul_pos hφ hK
  have e1 : ∀ e : ℝ, (φ * (g * K)) ^ e = g ^ e * (φ * K) ^ e := fun e => by
    rw [show φ * (g * K) = g * (φ * K) by ring, Real.mul_rpow hg.le hφK.le]
  have h1 : 0 < (φ * K) ^ (α - 1) := Real.rpow_pos_of_pos hφK _
  have h2 : 0 < (φ * K) ^ α := Real.rpow_pos_of_pos hφK _
  have h3 : 0 < L ^ (1 - α) := Real.rpow_pos_of_pos hL _
  have hga : g ^ (α - 1) * g = g ^ α := by rw [← Real.rpow_add_one hg.ne']; ring_nf
  refine ⟨?_, ?_, ?_⟩
  · simp only [p, e1]
    field_simp
  · simp only [C, e1]
    field_simp
  · simp only [p, e1]
    field_simp
    rw [← hga]

/-- LS, (15.7.7), p. 649: from the Euler equation (15.7.6) with `r_{t+1} = p_{t+1}A` and the
rates (15.7.4), `[(1 + ρ)^α]^σ = β((1 − δ)p_{t+1} + r_{t+1})/p_t` holds iff
`(1 + ρ)^{1−α(1−σ)} = β(1 − δ + A)`. -/
theorem eq_15_7_7 {α σ β δ A g : ℝ} (hg : 0 < g) :
    (g ^ α) ^ σ = β * ((1 - δ) * g ^ (α - 1) + g ^ (α - 1) * A) ↔
      g ^ (1 - α * (1 - σ)) = β * (1 - δ + A) := by
  have hpos : 0 < g ^ (α - 1) := Real.rpow_pos_of_pos hg _
  have e : (g ^ α) ^ σ = g ^ (1 - α * (1 - σ)) * g ^ (α - 1) := by
    rw [← Real.rpow_mul hg.le, ← Real.rpow_add hg]; ring_nf
  rw [e, show β * ((1 - δ) * g ^ (α - 1) + g ^ (α - 1) * A) =
    β * (1 - δ + A) * g ^ (α - 1) by ring]
  exact mul_left_inj' hpos.ne'

/-- LS, (15.7.8a), p. 650: with `n = 1 − α(1 − σ) > 0` and `x = 1 − δ + A > 0`, the growth factor
`(βx)^{1/n}` of (15.7.7) exceeds one iff `βx > 1`, and is at least one iff `βx ≥ 1`. -/
theorem eq_15_7_8a {α σ β δ A : ℝ} (hn : 0 < 1 - α * (1 - σ)) (hx : 0 < β * (1 - δ + A)) :
    (1 < (β * (1 - δ + A)) ^ (1 / (1 - α * (1 - σ))) ↔ 1 < β * (1 - δ + A)) ∧
      (1 ≤ (β * (1 - δ + A)) ^ (1 / (1 - α * (1 - σ))) ↔ 1 ≤ β * (1 - δ + A)) :=
  spill_growth_pos_iff hx hn

/-- LS, (15.7.8b), p. 650: with `1 + ρ = (βx)^{1/n}`, `n = 1 − α(1 − σ) > 0`, consumption grows
at `(1 + ρ)^α`, and finite utility `β[(1 + ρ)^α]^{1−σ} < 1`, that is
`β(βx)^{α(1−σ)/n} < 1`, is equivalent to `βx^{α(1−σ)} < 1`. -/
theorem eq_15_7_8b {α σ β x : ℝ} (hn : 0 < 1 - α * (1 - σ)) (hβ : 0 < β) (hx : 0 < x) :
    β * (((β * x) ^ (1 / (1 - α * (1 - σ)))) ^ α) ^ (1 - σ) < 1 ↔ β * x ^ (α * (1 - σ)) < 1 := by
  set n := 1 - α * (1 - σ) with hndef
  have hβx : 0 < β * x := mul_pos hβ hx
  have e1 : (((β * x) ^ (1 / n)) ^ α) ^ (1 - σ) = (β * x) ^ (α * (1 - σ) / n) := by
    rw [← Real.rpow_mul hβx.le, ← Real.rpow_mul hβx.le]; ring_nf
  rw [e1]
  have hl : 0 < β * (β * x) ^ (α * (1 - σ) / n) := mul_pos hβ (Real.rpow_pos_of_pos hβx _)
  have e2 : (β * (β * x) ^ (α * (1 - σ) / n)) ^ n = β * x ^ (α * (1 - σ)) := by
    rw [Real.mul_rpow hβ.le (Real.rpow_nonneg hβx.le _), ← Real.rpow_mul hβx.le,
      show α * (1 - σ) / n * n = α * (1 - σ) by field_simp, Real.mul_rpow hβ.le hx.le,
      ← mul_assoc, ← Real.rpow_add hβ, show n + α * (1 - σ) = 1 by rw [hndef]; ring,
      Real.rpow_one]
  rw [← e2]
  constructor
  · intro h; exact Real.rpow_lt_one hl.le h hn
  · intro h
    by_contra hc; push Not at hc
    exact absurd h (not_lt.2 (Real.one_le_rpow hc hn.le))

/-- LS, p. 650: **the equilibrium `φ` is unique.** With `n = 1 − α(1 − σ) > 0`, `A > 0`,
`0 < δ ≤ 1`, (15.7.8a) `β(1 − δ + A) ≥ 1` and (15.7.8b) `β(1 − δ + A)^{α(1−σ)} < 1`, there is a
unique `φ ∈ (0, 1)` with `[1 − δ + A(1 − φ)]^n = β(1 − δ + A)`. -/
theorem rebelo_unique_phi {α σ β δ A : ℝ} (hn : 0 < 1 - α * (1 - σ)) (hA : 0 < A)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (h8a : 1 ≤ β * (1 - δ + A))
    (h8b : β * (1 - δ + A) ^ (α * (1 - σ)) < 1) :
    ∃! φ, 0 < φ ∧ φ < 1 ∧ (1 - δ + A * (1 - φ)) ^ (1 - α * (1 - σ)) = β * (1 - δ + A) := by
  set n := 1 - α * (1 - σ) with hndef
  set x := 1 - δ + A with hxdef
  have hx : 0 < x := by simp only [hxdef]; linarith
  set h : ℝ → ℝ := fun φ => (1 - δ + A * (1 - φ)) ^ n with hh
  have hanti : StrictAntiOn h (Set.Icc 0 1) := fun a ha b hb hab => by
    simp only [hh]
    exact Real.rpow_lt_rpow (by nlinarith [hb.2]) (by nlinarith) hn
  have hcont : ContinuousOn h (Set.Icc 0 1) := fun φ hφ =>
    ((continuousAt_const.add (continuousAt_const.mul (continuousAt_const.sub
      continuousAt_id))).rpow_const (Or.inr hn.le)).continuousWithinAt
  have h0 : β * x < h 0 := by
    simp only [hh, sub_zero, mul_one]
    rw [← hxdef]
    have e : x ^ n = x * x ^ (-(α * (1 - σ))) := by
      have h' : (1 : ℝ) + -(α * (1 - σ)) ≠ 0 := by
        have : (1 : ℝ) + -(α * (1 - σ)) = n := by rw [hndef]; ring
        rw [this]; exact hn.ne'
      rw [← Real.rpow_one_add' hx.le h']
      congr 1
    rw [e, Real.rpow_neg hx.le]
    have hxe : 0 < x ^ (α * (1 - σ)) := Real.rpow_pos_of_pos hx _
    rw [lt_mul_inv_iff₀ hxe]
    nlinarith
  have h1 : h 1 < β * x := by
    simp only [hh, sub_self, mul_zero, add_zero]
    have : (1 - δ) ^ n < 1 := Real.rpow_lt_one (by linarith) (by linarith) hn
    linarith
  obtain ⟨φ, hφ, hφeq⟩ := intermediate_value_Icc' (zero_le_one) hcont ⟨h1.le, h0.le⟩
  have hφ0 : 0 < φ := by
    rcases eq_or_lt_of_le hφ.1 with e | e
    · rw [← e] at hφeq; linarith
    · exact e
  have hφ1 : φ < 1 := by
    rcases eq_or_lt_of_le hφ.2 with e | e
    · rw [e] at hφeq; linarith
    · exact e
  refine ⟨φ, ⟨hφ0, hφ1, hφeq⟩, fun ψ ⟨hψ0, hψ1, hψ⟩ => ?_⟩
  exact hanti.injOn ⟨hψ0.le, hψ1.le⟩ hφ (hψ.trans hφeq.symm)

/-- The Rebelo planner's feasible set: `K, K′ > 0`, nonnegative investment `K′ ≥ (1 − δ)K` and
positive consumption, `K′ < (1 − δ + A)K`. -/
def rebeloG (δ A : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 < x.1 ∧ 0 < x.2 ∧ (1 - δ) * x.1 ≤ x.2 ∧ x.2 < (1 - δ + A) * x.1}

/-- The Rebelo planner's return `u(L^{1−α}s^α)`, `s = ((1 − δ + A)K − K′)/A = φK`. -/
noncomputable def rebeloF (σ α L δ A : ℝ) (k k' : ℝ) : ℝ :=
  lsU σ (L ^ (1 - α) * (((1 - δ + A) * k - k') / A) ^ α)

/-- LS, p. 650: **the Rebelo balanced path is socially efficient.** With `0 < α < 1`, `A > 0`,
`g > 0` solving (15.7.7), `g^{1−α(1−σ)} = β(1 − δ + A)`, `1 − δ ≤ g < 1 − δ + A` (so
`φ = (1 − δ + A − g)/A ∈ (0, 1]`), the path `K_t = K₀gᵗ` is feasible and catching-up optimal for
`max ∑βᵗu(L^{1−α}(φ_tK_t)^α)` subject to (15.7.1). -/
theorem rebelo_bgp_optimal {σ β α L δ A g K0 : ℝ} (hσ : 0 ≤ σ) (hβ : 0 < β) (hα0 : 0 < α)
    (hα1 : α < 1) (hL : 0 < L) (hA : 0 < A) (hg : 0 < g)
    (hgeq : g ^ (1 - α * (1 - σ)) = β * (1 - δ + A)) (hg1 : 1 - δ ≤ g)
    (hgx : g < 1 - δ + A) (hK0 : 0 < K0) :
    (∀ t, ((fun t : ℕ => K0 * g ^ t) t, (fun t : ℕ => K0 * g ^ t) (t + 1)) ∈ rebeloG δ A) ∧
      DPExtensions.EulerTransversality.CatchingUp (rebeloG δ A) (rebeloF σ α L δ A) β
        (fun t : ℕ => K0 * g ^ t) := by
  set x := 1 - δ + A with hxdef
  have hx : 0 < x := by linarith
  set φ := (x - g) / A with hφ
  have hφ0 : 0 < φ := div_pos (by linarith) hA
  set K : ℕ → ℝ := fun t => K0 * g ^ t with hK
  have hKp : ∀ t, 0 < K t := fun t => by positivity
  have hKs : ∀ t, K (t + 1) = g * K t := fun t => by simp only [K, pow_succ]; ring
  have hs : ∀ t, (x * K t - K (t + 1)) / A = φ * K t := fun t => by
    rw [hKs t, hφ]; field_simp
  have hsp : ∀ t, 0 < φ * K t := fun t => mul_pos hφ0 (hKp t)
  have hL' : 0 < L ^ (1 - α) := Real.rpow_pos_of_pos hL _
  set c0 := L ^ (1 - α) * (φ * K0) ^ α with hc0
  have hc0p : 0 < c0 := mul_pos hL' (Real.rpow_pos_of_pos (mul_pos hφ0 hK0) _)
  have hC : ∀ t, L ^ (1 - α) * (φ * K t) ^ α = c0 * (g ^ α) ^ t := fun t => by
    simp only [K, hc0]
    rw [show φ * (K0 * g ^ t) = φ * K0 * g ^ t by ring,
      Real.mul_rpow (mul_pos hφ0 hK0).le (pow_nonneg hg.le t), basics_pow_rpow hg.le]
    ring
  set r0 := α * L ^ (1 - α) * (φ * K0) ^ (α - 1) with hr0
  have hr0p : 0 < r0 := mul_pos (mul_pos hα0 hL') (Real.rpow_pos_of_pos (mul_pos hφ0 hK0) _)
  have hr : ∀ t, α * L ^ (1 - α) * (φ * K t) ^ (α - 1) = r0 * (g ^ (α - 1)) ^ t := fun t => by
    simp only [K, hr0]
    rw [show φ * (K0 * g ^ t) = φ * K0 * g ^ t by ring,
      Real.mul_rpow (mul_pos hφ0 hK0).le (pow_nonneg hg.le t), basics_pow_rpow hg.le]
    ring
  have hga : 0 < g ^ α := Real.rpow_pos_of_pos hg _
  set m : ℕ → ℝ := fun t => (c0 * (g ^ α) ^ t) ^ (-σ) with hm
  have hm' : ∀ t, m t = c0 ^ (-σ) * ((g ^ α) ^ (-σ)) ^ t := fun t => by
    simp only [hm]; rw [Real.mul_rpow hc0p.le (pow_nonneg hga.le t), basics_pow_rpow hga.le]
  have hmpos : ∀ t, 0 < m t := fun t => Real.rpow_pos_of_pos (by positivity) _
  -- the key growth identity `β x (g^α)^{−σ} g^{α−1} = 1`
  have hkey : β * x * ((g ^ α) ^ (-σ) * g ^ (α - 1)) = 1 := by
    have e : (g ^ α) ^ (-σ) * g ^ (α - 1) = (g ^ (1 - α * (1 - σ)))⁻¹ := by
      rw [← Real.rpow_mul hg.le, ← Real.rpow_add hg, ← Real.rpow_neg hg.le]; ring_nf
    rw [e, hgeq]
    have : 0 < β * x := by rw [← hgeq]; exact Real.rpow_pos_of_pos hg _
    field_simp
  set P : ℕ → ℝ := fun t => m t * (r0 * (g ^ (α - 1)) ^ t) with hP
  have hPpos : ∀ t, 0 < P t := fun t => mul_pos (hmpos t) (mul_pos hr0p (by positivity))
  have hP1 : ∀ t, P (t + 1) = P t * ((g ^ α) ^ (-σ) * g ^ (α - 1)) := fun t => by
    simp only [hP, hm', pow_succ]; ring
  refine ⟨fun t => ⟨hKp t, hKp (t + 1), ?_, ?_⟩, ?_⟩
  · rw [hKs t]
    exact mul_le_mul_of_nonneg_right hg1 (hKp t).le
  · rw [hKs t]
    exact mul_lt_mul_of_pos_right hgx (hKp t)
  refine DPExtensions.EulerTransversality.euler_tvc_sufficient hβ.le
    (p := fun t => (P t * x / A) • LinearMap.id) (q := fun t => (-(P t / A)) • LinearMap.id)
    (fun t a b hab => ?_) (fun t v => ?_) (fun y hy t => ?_) ?_ |>.1
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, rebeloF]
    obtain ⟨ha, -, -, hab⟩ := hab
    simp only at ha hab
    rw [← hxdef, hs t]
    set s := (x * a - b) / A with hsdef
    have hs0 : 0 < s := div_pos (by linarith) hA
    have ht := DPExtensions.EulerTransversality.concave_tangent
      (Real.strictConcaveOn_rpow hα0 hα1).concaveOn (Set.mem_Ici.2 (hsp t).le)
      (Set.mem_Ici.2 hs0.le) (Real.hasDerivAt_rpow_const (p := α) (Or.inl (hsp t).ne'))
    have hCa : L ^ (1 - α) * s ^ α ≤ L ^ (1 - α) * (φ * K t) ^ α +
        α * L ^ (1 - α) * (φ * K t) ^ (α - 1) * (s - φ * K t) := by
      have := mul_le_mul_of_nonneg_left ht hL'.le
      linarith
    have hu := basics_lsU_le hσ (mul_pos hL' (Real.rpow_pos_of_pos (hsp t) α)) (mul_pos hL'
      (Real.rpow_pos_of_pos hs0 α))
    rw [hC t, hr t] at hCa
    rw [hC t] at hu ⊢
    have hmt : m t = (c0 * (g ^ α) ^ t) ^ (-σ) := rfl
    rw [← hmt] at hu
    have hsd : s - φ * K t = (x * (a - K t) - (b - K (t + 1))) / A := by
      rw [← hs t, hsdef]; field_simp; ring
    rw [hsd] at hCa
    have key := mul_le_mul_of_nonneg_left (sub_le_sub_right hCa (c0 * (g ^ α) ^ t))
      (hmpos t).le
    have e : m t * (c0 * (g ^ α) ^ t + r0 * (g ^ (α - 1)) ^ t *
        ((x * (a - K t) - (b - K (t + 1))) / A) - c0 * (g ^ α) ^ t) =
        P t * x / A * (a - K t) + -(P t / A) * (b - K (t + 1)) := by
      simp only [hP]; field_simp; ring
    linarith
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    rw [hP1]
    field_simp
    linear_combination (P t * v) * hkey
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    have hyt : 0 < y t := by
      rcases t with _ | t
      · rw [hy.1]; exact hKp 0
      · exact (hy.2 t).2.1
    exact mul_nonneg (div_nonneg (mul_nonneg (hPpos t).le hx.le) hA.le) hyt.le
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    have hPt : ∀ t, P t = P 0 * ((g ^ α) ^ (-σ) * g ^ (α - 1)) ^ t := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [hP1, ih, pow_succ]; ring
    have hr1 : β * ((g ^ α) ^ (-σ) * g ^ (α - 1)) * g < 1 := by
      have : β * ((g ^ α) ^ (-σ) * g ^ (α - 1)) * g = g / x := by
        rw [eq_div_iff hx.ne']; linear_combination g * hkey
      rw [this, div_lt_one hx]; exact hgx
    have hr0' : 0 ≤ β * ((g ^ α) ^ (-σ) * g ^ (α - 1)) * g := by positivity
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0' hr1).const_mul (P 0 * x / A * K0)
    rw [mul_zero] at hlim
    refine hlim.congr fun t => ?_
    rw [hPt t]
    simp only [mul_pow]
    ring

end LS.EconomicGrowth
