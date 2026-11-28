/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchMatchingLotteries.SeparateMarkets
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Exercises 29.5-29.11

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., Exercises 29.5-29.11,
pp. 1261-1268.

* **29.5** (a) (Marimon–Zilibotti): the match surplus `S(p) = (ph − (1 − β)U)/(1 − β(1 − s))`,
  the reservation match quality `p̄ = (1 − β)U/h`, `p̄ = b/h + φθc/(1 − φ)` from free entry, at most
  one equilibrium `(θ, p̄)`, and the steady-state unemployment rate.
* **29.6** (a) (Ljungqvist–Sargent): given the employment values, the value of unemployment with
  benefit `b` is the unique fixed point of `u = b + β∑ₖgₖmax{Eₖ, u}`, strictly increasing in `b`,
  so higher benefits (a higher replacement ratio) shrink the set of acceptable offers.
* **29.7** (temporary jobs): the unique continuation value, the reservation wage `(1 − β)Q`
  independent of the job's duration without layoff costs, the two reservation wages
  `(1 − β)Q + βμτ` (unemployed) `> (1 − β)(Q − τ)` (employed) with layoff costs, and the
  short-job reservation wage above the long-job one; the law of motion of `(N_s, N_l, U)`.
* **29.8** (Manuelli): (a)-(c) the DMP equations with a general matching function and the
  uniqueness of `θ`; (d) `y′ > y` raises `θ`; (e) the unemployment path after the jump, job
  creation and job destruction.
* **29.9** (workweek): (a) the joint surplus is maximised at `x = 1`; (b)-(c) equilibrium and
  (constrained) planner coincide iff `φ = α`; (d) a shorter workweek lowers tightness and raises
  unemployment.
* **29.10** (convex vacancy costs): (a) uniqueness and comparative statics of `θ` in `y`, `z` and
  `C′`; (b) the planner's condition and efficiency iff `φ = α`.
* **29.11** (subsistence and wealth): (a)-(b) `w*(0) = a < w*(1) = βEw < w*(2)`; (c) a constant
  unemployment rate under population growth; (d) redistributing towards wealthier types raises
  it; and the distribution of the duration of unemployment of a type-2 worker.
-/


namespace LS.SearchMatchingLotteries

open Filter Topology Set MeasureTheory

/-! ### Exercise 29.5 -/

/-- LS, Exercise 29.5(a), p. 1262: with `E(p) = w + β[sU + (1 − s)E(p)]` and
`J(p) = ph − w + β(1 − s)J(p)` (a destroyed job is a vacancy worth `0`), the match surplus is
`S(p) = E(p) − U + J(p) = (ph − (1 − β)U)/(1 − β(1 − s))`, whatever the wage. -/
theorem exercise_29_5_a_surplus {β s p hh w U E J : ℝ} (hd : 1 - β * (1 - s) ≠ 0)
    (hE : E = w + β * (s * U + (1 - s) * E)) (hJ : J = p * hh - w + β * (s * 0 + (1 - s) * J)) :
    E - U + J = (p * hh - (1 - β) * U) / (1 - β * (1 - s)) := by
  rw [eq_div_iff hd]
  linear_combination hE + hJ

/-- LS, Exercise 29.5(a): the match is formed iff `S(p) ≥ 0`, i.e. iff `p ≥ p̄ = (1 − β)U/h`. -/
theorem exercise_29_5_a_reservation {β s p hh U : ℝ} (hd : 0 < 1 - β * (1 - s)) (hh0 : 0 < hh) :
    0 ≤ (p * hh - (1 - β) * U) / (1 - β * (1 - s)) ↔ (1 - β) * U / hh ≤ p := by
  rw [div_nonneg_iff, div_le_iff₀ hh0]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · linarith
    · linarith
  · intro h; left; exact ⟨by linarith, hd.le⟩

/-- LS, Exercise 29.5(a): with `I = ∫S(p)⁺dG`, the worker's share `φI` and the firm's `(1 − φ)I`,
free entry `ch = βq(θ)(1 − φ)I` and `U = b + β[θq(θ)φI + U]` give
`(1 − β)U = b + φθch/(1 − φ)`, hence `p̄ = b/h + φθc/(1 − φ)`. -/
theorem exercise_29_5_a_U {β θ q φ c hh b U I : ℝ} (hφ1 : φ < 1) (hh0 : 0 < hh)
    (hentry : c * hh = β * q * ((1 - φ) * I)) (hU : U = b + β * (θ * q * (φ * I) + U)) :
    (1 - β) * U = b + φ * θ * c * hh / (1 - φ) ∧
      (1 - β) * U / hh = b / hh + φ * θ * c / (1 - φ) := by
  have h1φ : (1 - φ) ≠ 0 := by linarith
  have key : (1 - β) * U = b + φ * θ * c * hh / (1 - φ) := by
    have : β * q * I = c * hh / (1 - φ) := by
      rw [eq_div_iff h1φ]; linarith
    have e : β * (θ * q * (φ * I)) = φ * θ * (β * q * I) := by ring
    rw [this] at e
    have : (1 - β) * U = b + β * (θ * q * (φ * I)) := by linarith
    rw [this, e]; ring
  refine ⟨key, ?_⟩
  rw [key]; field_simp

/-- LS, Exercise 29.5(a): the equilibrium `(θ, p̄)` is unique: if `p̄ᵢ = b/h + φθᵢc/(1 − φ)` and
`K = q(θᵢ)I(p̄ᵢ)` (`K > 0`) for `i = 1, 2`, with `q > 0` strictly decreasing and `I` (the expected
surplus) nonincreasing, then `θ₁ = θ₂`. -/
theorem exercise_29_5_a_unique {q Ib : ℝ → ℝ} (hq : StrictAntiOn q (Ioi 0))
    (hqpos : ∀ θ, 0 < θ → 0 < q θ) (hI : Antitone Ib) {b hh φ c K θ₁ θ₂ : ℝ} (hφ0 : 0 < φ)
    (hφ1 : φ < 1) (hc : 0 < c) (hK : 0 < K) (h₁ : 0 < θ₁) (h₂ : 0 < θ₂)
    (e₁ : K = q θ₁ * Ib (b / hh + φ * θ₁ * c / (1 - φ)))
    (e₂ : K = q θ₂ * Ib (b / hh + φ * θ₂ * c / (1 - φ))) : θ₁ = θ₂ := by
  have h1φ : 0 < 1 - φ := by linarith
  have key : ∀ a a', 0 < a → 0 < a' → a < a' →
      K = q a * Ib (b / hh + φ * a * c / (1 - φ)) →
      K = q a' * Ib (b / hh + φ * a' * c / (1 - φ)) → False := by
    intro a a' ha ha' hlt ea ea'
    have hpa : b / hh + φ * a * c / (1 - φ) ≤ b / hh + φ * a' * c / (1 - φ) := by
      have : φ * a * c ≤ φ * a' * c := by
        have := mul_le_mul_of_nonneg_left hlt.le hφ0.le
        nlinarith
      linarith [div_le_div_of_nonneg_right this h1φ.le]
    have hIa := hI hpa
    have hqa : q a' < q a := hq (mem_Ioi.2 ha) (mem_Ioi.2 ha') hlt
    have hIpos : 0 < Ib (b / hh + φ * a' * c / (1 - φ)) := by
      by_contra hcon
      have := mul_nonpos_of_nonneg_of_nonpos (hqpos a' ha').le (not_lt.1 hcon)
      linarith
    have := hqpos a' ha'
    nlinarith
  rcases lt_trichotomy θ₁ θ₂ with h | h | h
  · exact (key θ₁ θ₂ h₁ h₂ h e₁ e₂).elim
  · exact h
  · exact (key θ₂ θ₁ h₂ h₁ h e₂ e₁).elim

/-- LS, Exercise 29.5(a): in a steady state, `s(1 − u) = θq(θ)[1 − G(p̄)]u` iff
`u = s/(s + θq(θ)[1 − G(p̄)])` ((29.3.2) with the acceptance probability). -/
theorem exercise_29_5_a_u {s θ q Gb u : ℝ} (hd : 0 < s + θ * q * (1 - Gb)) :
    s * (1 - u) = θ * q * (1 - Gb) * u ↔ u = s / (s + θ * q * (1 - Gb)) :=
  eq_29_3_2 hd

/-! ### Exercise 29.6 -/

/-- LS, Exercise 29.6(a), p. 1262: with finitely many wage offers `k` (probabilities `gₖ`) and
given employment values `Eₖ` at the worker's human capital, the value of unemployment with
benefit `b` (after a rejection the worker stays unemployed with the same `b` and `h`) is the unique
`u` with `u = b + β∑ₖgₖmax{Eₖ, u}`. -/
theorem exercise_29_6_a_exists {K : Type*} [Fintype K] {g E : K → ℝ} (hg0 : ∀ k, 0 ≤ g k)
    (hg1 : ∑ k, g k = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (b : ℝ) :
    ∃! u : ℝ, u = b + β * ∑ k, g k * max (E k) u := by
  set T : ℝ → ℝ := fun u ↦ b + β * ∑ k, g k * max (E k) u with hT
  have hc : ContractingWith β.toNNReal T := by
    refine ⟨Real.toNNReal_lt_one.2 hβ1, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [Real.coe_toNNReal β hβ0, Real.dist_eq, Real.dist_eq]
    simp only [hT, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg hβ0]
    refine mul_le_mul_of_nonneg_left ?_ hβ0
    calc |∑ k, g k * (max (E k) u - max (E k) v)|
        ≤ ∑ k, |g k * (max (E k) u - max (E k) v)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, g k * |u - v| := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul, abs_of_nonneg (hg0 k)]
          refine mul_le_mul_of_nonneg_left ?_ (hg0 k)
          rw [max_comm (E k), max_comm (E k)]
          exact abs_max_sub_max_le_abs _ _ _
      _ = |u - v| := by rw [← Finset.sum_mul, hg1, one_mul]
  exact ⟨_, (hc.fixedPoint_isFixedPt).symm, fun u hu ↦ hc.fixedPoint_unique hu.symm⟩

/-- LS, Exercise 29.6(a): the value of unemployment is strictly increasing in the benefit, so a
higher benefit (a higher replacement ratio `γ`, or higher past earnings) makes the worker accept a
subset of the offers he accepted before: reservation-wage behaviour shifts up. -/
theorem exercise_29_6_a_mono {K : Type*} [Fintype K] {g E : K → ℝ} (hg0 : ∀ k, 0 ≤ g k)
    (hg1 : ∑ k, g k = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {b b' u u' : ℝ} (hbb' : b < b')
    (hu : u = b + β * ∑ k, g k * max (E k) u) (hu' : u' = b' + β * ∑ k, g k * max (E k) u') :
    u < u' ∧ ∀ k, u' ≤ E k → u ≤ E k := by
  have hlt : u < u' := by
    by_contra hcon
    have hle : u' ≤ u := not_lt.1 hcon
    have hs : ∑ k, g k * max (E k) u' ≥ ∑ k, g k * max (E k) u - (u - u') := by
      have : ∀ k, g k * max (E k) u' ≥ g k * max (E k) u - g k * (u - u') := by
        intro k
        have : max (E k) u - (u - u') ≤ max (E k) u' := by
          rcases le_total (E k) u' with h | h
          · rw [max_eq_right h, max_eq_right (h.trans hle)]; linarith
          · rw [max_eq_left h]
            rcases le_total (E k) u with h' | h'
            · rw [max_eq_right h']; linarith
            · rw [max_eq_left h']; linarith
        nlinarith [hg0 k]
      calc ∑ k, g k * max (E k) u' ≥ ∑ k, (g k * max (E k) u - g k * (u - u')) :=
            Finset.sum_le_sum fun k _ ↦ this k
        _ = ∑ k, g k * max (E k) u - (u - u') := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hg1, one_mul]
    have : u' - u ≥ (b' - b) - β * (u - u') := by
      rw [hu', hu]
      nlinarith
    nlinarith
  exact ⟨hlt, fun k hk ↦ hlt.le.trans hk⟩

/-! ### Exercise 29.7 -/

/-- The continuation value of Exercise 29.7 for a job with wage `w`, loss probability `μ`,
outside value `Q` and layoff cost `τ` (`τ = 0` without layoff costs). -/
noncomputable def ex297e (β μ τ Q w : ℝ) : ℝ :=
  if (1 - β) * (Q - τ) ≤ w then (w + β * μ * (Q - τ)) / (1 - β * (1 - μ)) else w + β * (Q - τ)

/-- LS, Exercise 29.7(a), p. 1263: the value of working at `w`,
`e = w + β[μ(Q − τ) + (1 − μ)max{e, Q − τ}]`, has exactly one solution, `ex297e`. -/
theorem exercise_29_7_a {β μ τ Q w : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1) :
    ex297e β μ τ Q w = w + β * (μ * (Q - τ) + (1 - μ) * max (ex297e β μ τ Q w) (Q - τ)) ∧
      ∀ e, e = w + β * (μ * (Q - τ) + (1 - μ) * max e (Q - τ)) → e = ex297e β μ τ Q w := by
  have hD : 0 < 1 - β * (1 - μ) := by nlinarith
  have hfix : ex297e β μ τ Q w =
      w + β * (μ * (Q - τ) + (1 - μ) * max (ex297e β μ τ Q w) (Q - τ)) := by
    simp only [ex297e]
    split_ifs with h
    · have : Q - τ ≤ (w + β * μ * (Q - τ)) / (1 - β * (1 - μ)) := by
        rw [le_div_iff₀ hD]; nlinarith
      rw [max_eq_left this]
      field_simp; ring
    · rw [max_eq_right (by nlinarith)]; ring
  refine ⟨hfix, fun e he ↦ ?_⟩
  set e' := ex297e β μ τ Q w
  have hb : 0 ≤ β * (1 - μ) := mul_nonneg hβ0 (by linarith)
  have hd : |e - e'| ≤ β * (1 - μ) * |e - e'| := by
    have key : e - e' = β * (1 - μ) * (max e (Q - τ) - max e' (Q - τ)) := by
      have := hfix; linear_combination he - this
    conv_lhs => rw [key]
    rw [abs_mul, abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs _ _ _) hb
  have hb1 : β * (1 - μ) < 1 := by nlinarith
  have : |e - e'| = 0 := by nlinarith [abs_nonneg (e - e')]
  exact sub_eq_zero.1 (abs_eq_zero.1 this)

/-- LS, Exercise 29.7(c), p. 1264: with a layoff cost `τ ≥ 0`, a previously unemployed worker
accepts last period's offer iff `e ≥ Q`, i.e. iff `w ≥ (1 − β)Q + βμτ`; a previously employed
worker keeps working iff `e ≥ Q − τ`, i.e. iff `w ≥ (1 − β)(Q − τ)`; the second reservation wage
is lower when `τ > 0`. -/
theorem exercise_29_7_c {β μ τ Q w : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hμ0 : 0 ≤ μ)
    (hτ : 0 ≤ τ) :
    (Q ≤ ex297e β μ τ Q w ↔ (1 - β) * Q + β * μ * τ ≤ w) ∧
      (Q - τ ≤ ex297e β μ τ Q w ↔ (1 - β) * (Q - τ) ≤ w) ∧
      (0 < τ → (1 - β) * (Q - τ) < (1 - β) * Q + β * μ * τ) := by
  have hD : 0 < 1 - β * (1 - μ) := by nlinarith
  refine ⟨?_, ?_, fun hτ' ↦ by nlinarith⟩
  · simp only [ex297e]
    split_ifs with h
    · rw [le_div_iff₀ hD]; constructor <;> intro h' <;> nlinarith
    · constructor
      · intro h'; nlinarith
      · intro h'; nlinarith
  · simp only [ex297e]
    split_ifs with h
    · rw [le_div_iff₀ hD]; constructor <;> intro _ <;> nlinarith
    · constructor
      · intro h'; nlinarith
      · intro h'; exact absurd h' h

/-- LS, Exercise 29.7(b), p. 1264: without layoff costs the reservation wage `(1 − β)Q` does not
depend on whether the job is short- or long-lasting: for every `μ`, `e_μ(w) ≥ Q ⟺ w ≥ (1 − β)Q`.
(At `w = (1 − β)Q` the job pays the annuity value of searching, whatever its duration.) -/
theorem exercise_29_7_b {β μ Q w : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hμ0 : 0 ≤ μ) :
    Q ≤ ex297e β μ 0 Q w ↔ (1 - β) * Q ≤ w := by
  have := (exercise_29_7_c (Q := Q) (w := w) hβ0 hβ1 hμ0 le_rfl).1
  rw [this, mul_zero, add_zero]

/-- LS, Exercise 29.7(d), p. 1264: with a layoff cost `τ > 0`, an unemployed worker's
reservation wage for a short-lasting job (`μ_s`) exceeds that for a long-lasting job
(`μ_l < μ_s`): `(1 − β)Q + βμ_sτ > (1 − β)Q + βμ_lτ`. -/
theorem exercise_29_7_d {β μs μl τ Q : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (hμ : μl < μs) :
    (1 - β) * Q + β * μl * τ < (1 - β) * Q + β * μs * τ := by
  have := mul_lt_mul_of_pos_left hμ (mul_pos hβ hτ)
  nlinarith

/-- LS, Exercise 29.7(e), p. 1264: with the reservation wages `w̄_s, w̄_l` (accepted jobs are
never quit, since the employed worker's reservation wage is lower) the fractions employed in short
and long jobs and unemployed evolve by
`N_s′ = (1 − μ_s)N_s + π_s[1 − F(w̄_s)]U`, `N_l′ = (1 − μ_l)N_l + π_l[1 − F(w̄_l)]U`,
`U′ = μ_sN_s + μ_lN_l + [π_sF(w̄_s) + π_lF(w̄_l)]U`, which preserves the population. -/
theorem exercise_29_7_e {μs μl πs πl Fs Fl Ns Nl U : ℝ} (hπ : πs + πl = 1)
    (h : Ns + Nl + U = 1) :
    ((1 - μs) * Ns + πs * (1 - Fs) * U) + ((1 - μl) * Nl + πl * (1 - Fl) * U) +
      (μs * Ns + μl * Nl + (πs * Fs + πl * Fl) * U) = 1 := by
  linear_combination h + U * hπ

/-! ### Exercise 29.8 -/

/-- LS, Exercise 29.8(a)-(b), p. 1265, for a general matching function: zero profits give
`w = y − (r + s)c/q(θ)` ((29.3.6)) and Nash bargaining gives `w = z + φ(y − z + θc)` ((29.3.13)). -/
theorem exercise_29_8_ab {r s φ y z c θ q w a J : ℝ} (hr : 0 < 1 + r) (hq : 0 < q) (hφ1 : φ < 1)
    (h3 : J = y - w + 1 / (1 + r) * (s * 0 + (1 - s) * J)) (h5 : J = c / (1 / (1 + r) * q))
    (h11 : w = a + φ * (y - a)) (h12 : a = z + φ * θ * c / (1 - φ)) :
    w = y - (r + s) / q * c ∧ w = z + φ * (y - z + θ * c) :=
  ⟨eq_29_3_6 hr hq h3 h5, eq_29_3_13 hφ1 h11 h12⟩

/-- LS, Exercise 29.8(c), p. 1265: the equilibrium tightness solves (29.3.14), whose right side
is strictly increasing in `θ` when `q` is positive and strictly decreasing; so there is at most one
equilibrium `θ` (one exactly, with Cobb–Douglas matching, `mp_cd_existsUnique`). -/
theorem exercise_29_8_c {q : ℝ → ℝ} (hq : StrictAntiOn q (Ioi 0))
    (hqpos : ∀ θ, 0 < θ → 0 < q θ) {r s φ c y z θ₁ θ₂ : ℝ} (hrs : 0 < r + s) (hφ0 : 0 ≤ φ)
    (hφ1 : φ < 1) (hc : 0 < c) (h₁ : 0 < θ₁) (h₂ : 0 < θ₂)
    (e₁ : y - z = (r + s + φ * θ₁ * q θ₁) * c / ((1 - φ) * q θ₁))
    (e₂ : y - z = (r + s + φ * θ₂ * q θ₂) * c / ((1 - φ) * q θ₂)) : θ₁ = θ₂ := by
  have h1φ : 0 < 1 - φ := by linarith
  have hform : ∀ θ, 0 < θ → (r + s + φ * θ * q θ) * c / ((1 - φ) * q θ) =
      c / (1 - φ) * ((r + s) / q θ + φ * θ) := by
    intro θ hθ; have := hqpos θ hθ; field_simp
  have hmono : ∀ a b, 0 < a → a < b → c / (1 - φ) * ((r + s) / q a + φ * a) <
      c / (1 - φ) * ((r + s) / q b + φ * b) := by
    intro a b ha hab
    have hb : 0 < b := ha.trans hab
    have hqab : q b < q a := hq (mem_Ioi.2 ha) (mem_Ioi.2 hb) hab
    have : (r + s) / q a < (r + s) / q b := div_lt_div_of_pos_left hrs (hqpos b hb) hqab
    have : φ * a ≤ φ * b := mul_le_mul_of_nonneg_left hab.le hφ0
    exact mul_lt_mul_of_pos_left (by linarith) (div_pos hc h1φ)
  rw [hform θ₁ h₁] at e₁
  rw [hform θ₂ h₂] at e₂
  rcases lt_trichotomy θ₁ θ₂ with h | h | h
  · have := hmono _ _ h₁ h; linarith
  · exact h
  · have := hmono _ _ h₂ h; linarith

/-- LS, Exercise 29.8(d), p. 1265: a permanent rise in productivity `y′ > y` raises the
equilibrium tightness, `θ′ > θ` (Cobb–Douglas matching). The tightness condition involves no
state variable (not `u`), so `θ` jumps at once to `θ′`. -/
theorem exercise_29_8_d {A α r s c z φ y y' θ θ' : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hrs : 0 < r + s) (hc : 0 < c) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (hθ : 0 < θ) (hθ' : 0 < θ')
    (hyy' : y < y') (h : y - z = (r + s + φ * θ * cdq A α θ) * c / ((1 - φ) * cdq A α θ))
    (h' : y' - z = (r + s + φ * θ' * cdq A α θ') * c / ((1 - φ) * cdq A α θ')) : θ < θ' :=
  mp_theta_mono_y hA hα hrs hc hφ0 hφ1 hθ hθ' hyy' h h'

/-- LS, Exercise 29.8(e), p. 1265: with job-finding rate `f = θ′q(θ′)` constant after the jump,
`u_{t+1} = u_t + JD_t − JC_t`, `JD_t = s(1 − u_t)`, `JC_t = fu_t`, has the solution
`u_t = u* + (1 − s − f)ᵗ(u₀ − u*)`, `u* = s/(s + f)`; if `s + f ≤ 1` and `u₀ ≥ u*`, unemployment
falls monotonically to `u*`, job creation falls and job destruction rises, both converging to
`su*·f/s = fu*`. -/
theorem exercise_29_8_e {s f : ℝ} {u : ℕ → ℝ} (hs : 0 < s) (hf : 0 < f) (hsf : s + f ≤ 1)
    (hrec : ∀ t, u (t + 1) = u t + s * (1 - u t) - f * u t) (h0 : s / (s + f) ≤ u 0) :
    (∀ t, u t = s / (s + f) + (1 - s - f) ^ t * (u 0 - s / (s + f))) ∧
      (∀ t, u (t + 1) ≤ u t) ∧ (∀ t, s / (s + f) ≤ u t) ∧
      (∀ t, f * u (t + 1) ≤ f * u t ∧ s * (1 - u t) ≤ s * (1 - u (t + 1))) ∧
      Tendsto u atTop (𝓝 (s / (s + f))) := by
  set us := s / (s + f) with hus
  have hsf0 : 0 < s + f := by linarith
  have hfix : us = us + s * (1 - us) - f * us := by
    have : s * (1 - us) - f * us = 0 := by rw [hus]; field_simp; ring
    linarith
  have hclosed : ∀ t, u t = us + (1 - s - f) ^ t * (u 0 - us) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [hrec t, ih, pow_succ]; linear_combination (-1 : ℝ) * hfix
  have hr0 : 0 ≤ 1 - s - f := by linarith
  have hr1 : 1 - s - f < 1 := by linarith
  have hd0 : 0 ≤ u 0 - us := by linarith
  have hdec : ∀ t, u (t + 1) ≤ u t := by
    intro t
    rw [hclosed (t + 1), hclosed t, pow_succ]
    have := pow_nonneg hr0 t
    have : (1 - s - f) ^ t * (1 - s - f) * (u 0 - us) ≤ (1 - s - f) ^ t * (u 0 - us) := by
      have := mul_nonneg this hd0
      nlinarith
    linarith
  have hge : ∀ t, us ≤ u t := fun t ↦ by
    rw [hclosed t]; have := pow_nonneg hr0 t; nlinarith
  refine ⟨hclosed, hdec, hge, fun t ↦ ⟨mul_le_mul_of_nonneg_left (hdec t) hf.le,
    mul_le_mul_of_nonneg_left (by linarith [hdec t]) hs.le⟩, ?_⟩
  have ht : Tendsto (fun t ↦ us + (1 - s - f) ^ t * (u 0 - us)) atTop (𝓝 (us + 0 * (u 0 - us))) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const _)
  rw [zero_mul, add_zero] at ht
  exact ht.congr fun t ↦ (hclosed t).symm

/-! ### Exercise 29.9 -/

/-- LS, Exercise 29.9(a), p. 1266: a match with workweek `x ∈ [0, 1]` produces `yx` at work and
`z(1 − x)` at home; its surplus over unemployment `(y − z)x` is strictly maximised at `x = 1` when
`y > z`, so in the unconstrained equilibrium `x = 1` and the model is the basic one of §29.3. -/
theorem exercise_29_9_a {y z x : ℝ} (hyz : z < y) (hx1 : x < 1) :
    y * x + z * (1 - x) - z < y * 1 + z * (1 - 1) - z := by nlinarith

/-- LS, Exercise 29.9(b)-(c), p. 1266: with workweek `x ∈ (0, 1]` (`x = 1` unconstrained, `x = x*`
restricted) the equilibrium condition is (29.3.14) with `y − z` replaced by `(y − z)x`, and the
(constrained) planner's is (29.3.19) likewise; with `q = Aθ^{−α}` they have the same solution iff
`φ = α`. -/
theorem exercise_29_9_bc {A α r s c y z x φ θe θp : ℝ} (hA : 0 < A) (hα0 : 0 < α)
    (hα1 : α < 1) (hrs : 0 < r + s) (hc : 0 < c) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1) (he0 : 0 < θe)
    (hp0 : 0 < θp)
    (he : (y - z) * x - 0 = (r + s + φ * θe * cdq A α θe) * c / ((1 - φ) * cdq A α θe))
    (hp : (y - z) * x - 0 = (r + s + α * θp * cdq A α θp) * c / ((1 - α) * cdq A α θp)) :
    θe = θp ↔ φ = α :=
  (mp_hosios_cd hA hα0 hα1 hrs hc hφ0 hφ1 he0 hp0 he hp).1

/-- LS, Exercise 29.9(d), p. 1267: a tighter workweek restriction `x* < x**` lowers market
tightness and raises unemployment `u = s/(s + Aθ^{1−α})` (fewer jobs); the per-period payment
`wx + z(1 − x) = z + φ[(y − z)x + θc]` falls. -/
theorem exercise_29_9_d {A α r s c y z φ x x' θ θ' : ℝ} (hA : 0 < A) (hα0 : 0 < α)
    (hα1 : α < 1) (hrs : 0 < r + s) (hs : 0 < s) (hc : 0 < c) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1)
    (hyz : z < y) (hxx' : x < x') (hθ : 0 < θ) (hθ' : 0 < θ')
    (h : (y - z) * x - 0 = (r + s + φ * θ * cdq A α θ) * c / ((1 - φ) * cdq A α θ))
    (h' : (y - z) * x' - 0 = (r + s + φ * θ' * cdq A α θ') * c / ((1 - φ) * cdq A α θ')) :
    θ < θ' ∧ s / (s + A * θ' ^ (1 - α)) < s / (s + A * θ ^ (1 - α)) ∧
      z + φ * ((y - z) * x + θ * c) ≤ z + φ * ((y - z) * x' + θ' * c) := by
  have hlt : θ < θ' := mp_theta_mono_y hA hα0 hrs hc hφ0 hφ1 hθ hθ'
    (by nlinarith : (y - z) * x < (y - z) * x') h h'
  refine ⟨hlt, ?_, ?_⟩
  · have : θ ^ (1 - α) < θ' ^ (1 - α) := Real.rpow_lt_rpow hθ.le hlt (by linarith)
    have hp := Real.rpow_pos_of_pos hθ (1 - α)
    exact div_lt_div_of_pos_left hs (by positivity) (by nlinarith)
  · have : (y - z) * x + θ * c ≤ (y - z) * x' + θ' * c := by nlinarith
    nlinarith

/-! ### Exercise 29.10 -/

/-- Vacancies per worker in the steady state of Exercise 29.10: `v(θ) = θu(θ)`,
`u = s/(s + θq(θ))`, with `q = Aθ^{−α}` is `θs/(s + Aθ^{1−α})`; it is strictly increasing. -/
theorem exercise_29_10_v_mono {A α s : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hs : 0 < s) :
    StrictMonoOn (fun θ ↦ θ * s / (s + A * θ ^ (1 - α))) (Ioi 0) := by
  intro a ha b hb hab
  have ha' : 0 < a := ha
  have hb' : 0 < b := hb
  have hform : ∀ t, 0 < t → t * s / (s + A * t ^ (1 - α)) = s / (s / t + A * t ^ (-α)) := by
    intro t ht
    rw [Real.rpow_sub ht, Real.rpow_one, Real.rpow_neg ht.le]
    have := Real.rpow_pos_of_pos ht α
    field_simp
  simp only
  rw [hform a ha', hform b hb']
  have h1 : s / b < s / a := div_lt_div_of_pos_left hs ha' hab
  have h2 : b ^ (-α) < a ^ (-α) := Real.rpow_lt_rpow_of_neg ha' hab (by linarith)
  have hpos : 0 < s / b + A * b ^ (-α) := by
    have := Real.rpow_pos_of_pos hb' (-α); positivity
  exact div_lt_div_of_pos_left hs hpos (by nlinarith)

/-- LS, Exercise 29.10(a), p. 1267: with vacancies supplied at the price `C′(v)`, the
equilibrium condition is `y − z = (r + s + φθq)C′(v(θ))/((1 − φ)q)`. With Cobb–Douglas matching and
`C′` positive and increasing its right side is strictly increasing in `θ`; hence a larger `y − z`
(a higher `y` or a lower `z`) gives a strictly higher `θ`, and a uniformly higher marginal cost
schedule `C₂′ ≥ C₁′` a weakly lower `θ`. -/
theorem exercise_29_10_a {A α r s φ : ℝ} {Cp₁ Cp₂ : ℝ → ℝ} (hA : 0 < A) (hα0 : 0 < α)
    (hrs : 0 < r + s) (hs : 0 < s) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1)
    (hC₁ : MonotoneOn Cp₁ (Ioi 0)) (hC₁pos : ∀ v, 0 < v → 0 < Cp₁ v) {Y Y' θ θ' : ℝ}
    (hθ : 0 < θ) (hθ' : 0 < θ') :
    (Y < Y' → Y = (r + s + φ * θ * cdq A α θ) * Cp₁ (θ * s / (s + A * θ ^ (1 - α))) /
        ((1 - φ) * cdq A α θ) →
      Y' = (r + s + φ * θ' * cdq A α θ') * Cp₁ (θ' * s / (s + A * θ' ^ (1 - α))) /
        ((1 - φ) * cdq A α θ') → θ < θ') ∧
    ((∀ v, 0 < v → Cp₁ v ≤ Cp₂ v) →
      Y = (r + s + φ * θ * cdq A α θ) * Cp₁ (θ * s / (s + A * θ ^ (1 - α))) /
        ((1 - φ) * cdq A α θ) →
      Y = (r + s + φ * θ' * cdq A α θ') * Cp₂ (θ' * s / (s + A * θ' ^ (1 - α))) /
        ((1 - φ) * cdq A α θ') → θ' ≤ θ) := by
  have h1φ : 0 < 1 - φ := by linarith
  set v : ℝ → ℝ := fun t ↦ t * s / (s + A * t ^ (1 - α)) with hv
  have hvpos : ∀ t, 0 < t → 0 < v t := fun t ht ↦ by
    have := Real.rpow_pos_of_pos ht (1 - α); simp only [hv]; positivity
  have hvm := exercise_29_10_v_mono hA hα0 hs
  have hG := mp_cd_strictMono (c := 1) hA hα0 hrs hφ0 hφ1 one_pos
  have hform : ∀ (Cp : ℝ → ℝ) t, 0 < t → (r + s + φ * t * cdq A α t) * Cp (v t) /
      ((1 - φ) * cdq A α t) = Cp (v t) * (1 / (1 - φ) * ((r + s) / A * t ^ α + φ * t)) := by
    intro Cp t ht
    rw [show (r + s + φ * t * cdq A α t) * Cp (v t) / ((1 - φ) * cdq A α t) =
      (r + s + φ * t * cdq A α t) * 1 / ((1 - φ) * cdq A α t) * Cp (v t) by ring,
      mp_cd_rhs hA hφ1 ht]
    ring
  have hRpos : ∀ t, 0 < t → 0 < 1 / (1 - φ) * ((r + s) / A * t ^ α + φ * t) := fun t ht ↦ by
    have := Real.rpow_pos_of_pos ht α
    have : 0 ≤ φ * t := mul_nonneg hφ0 ht.le
    have : 0 < (r + s) / A * t ^ α := by positivity
    positivity
  -- strict monotonicity of the right side in `θ`
  have hRmono : ∀ a b, 0 < a → a < b → Cp₁ (v a) * (1 / (1 - φ) * ((r + s) / A * a ^ α + φ * a)) <
      Cp₁ (v b) * (1 / (1 - φ) * ((r + s) / A * b ^ α + φ * b)) := by
    intro a b ha hab
    have hb : 0 < b := ha.trans hab
    have hCv : Cp₁ (v a) ≤ Cp₁ (v b) :=
      hC₁ (mem_Ioi.2 (hvpos a ha)) (mem_Ioi.2 (hvpos b hb)) (hvm ha hb hab).le
    have hg := hG (mem_Ici.2 ha.le) (mem_Ici.2 hb.le) hab
    simp only [] at hg
    have := hC₁pos (v a) (hvpos a ha)
    have := hRpos a ha
    nlinarith
  refine ⟨fun hYY' hY hY' ↦ ?_, fun hC hY hY' ↦ ?_⟩
  · rw [hform Cp₁ θ hθ] at hY
    rw [hform Cp₁ θ' hθ'] at hY'
    by_contra hcon
    rcases eq_or_lt_of_le (not_lt.1 hcon) with h | h
    · rw [h] at hY'; linarith
    · have := hRmono θ' θ hθ' h; linarith
  · rw [hform Cp₁ θ hθ] at hY
    rw [hform Cp₂ θ' hθ'] at hY'
    by_contra hcon
    have h : θ < θ' := not_le.1 hcon
    have h1 := hRmono θ θ' hθ h
    have h2 : Cp₁ (v θ') * (1 / (1 - φ) * ((r + s) / A * θ' ^ α + φ * θ')) ≤
        Cp₂ (v θ') * (1 / (1 - φ) * ((r + s) / A * θ' ^ α + φ * θ')) :=
      mul_le_mul_of_nonneg_right (hC _ (hvpos θ' hθ')) (hRpos θ' hθ').le
    linarith

/-- LS, Exercise 29.10(b), p. 1267: the planner's first-order conditions with vacancy cost
`C(v)` are those of (29.3.17)-(29.3.18) with `c` replaced by `C′(v)`, so at a stationary
solution `y − z = (r + s + αθq)C′(v)/((1 − α)q)` ((29.3.19)); the market equilibrium (with the
same `θ`, `v`) is efficient iff `φ = α`. -/
theorem exercise_29_10_b {r s α φ y z θ q q' Cv lam : ℝ} (t : ℕ) (hr : 0 < 1 + r)
    (hrs : 0 < r + s) (hα1 : α < 1) (hφ1 : φ < 1) (hq : 0 < q) (hθ : 0 < θ) (hC : 0 < Cv)
    (hel : q' * θ = -α * q)
    (h17 : -(1 / (1 + r)) ^ t * Cv + (1 / (1 + r)) ^ t * lam * (q' * θ + q) = 0)
    (h18 : -((1 / (1 + r)) ^ t * lam) + (1 / (1 + r)) ^ (t + 1) * (y - z) +
      (1 / (1 + r)) ^ (t + 1) * lam * ((1 - s) + q' * θ ^ 2) = 0)
    (heq : y - z = (r + s + φ * θ * q) * Cv / ((1 - φ) * q)) :
    y - z = (r + s + α * θ * q) * Cv / ((1 - α) * q) ∧ φ = α := by
  have hp := eq_29_3_19 t hr hα1 hq hel h17 h18
  exact ⟨hp, mp_hosios hrs hC hθ hq hφ1 hα1 heq hp⟩

/-! ### Exercise 29.11 -/

/-- LS, Exercise 29.11(a), p. 1268: wealth evolves as `k′ = (k − a)/β` (`1 + r = β⁻¹`) while
unemployed, so a type-2 worker (`a(1 + β)`) becomes type 1 (`a`) and a type-1 worker type 0 (`0`)
after one rejection; a type-0 worker cannot finance a period without income (`0 < a`), so must
accept every offer in `[a, b]`: `w*(0) = a`. A type-1 worker compares `w/(1 − β)` with the value
`βEw/(1 − β)` of rejecting once and then accepting, so accepts iff `w ≥ w*(1) = βEw`. -/
theorem exercise_29_11_a {a β Ew w : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (a * (1 + β) - a) / β = a ∧ (a - a) / β = 0 ∧
      (β * Ew / (1 - β) ≤ w / (1 - β) ↔ β * Ew ≤ w) := by
  have h1β : 0 < 1 - β := by linarith
  refine ⟨by field_simp; ring, by simp, div_le_div_iff_of_pos_right h1β⟩

/-- LS, Exercise 29.11(b), p. 1268: with `Ew > a/β` and offers below `βEw` having positive
probability (`a` lies in the support), `w*(0) = a < w*(1) = βEw < w*(2) = β∫max{w, w*(1)} dF`:
wealthier workers are choosier, so financial wealth and the probability of employment are
negatively related across workers. -/
theorem exercise_29_11_b {F : Measure ℝ} [IsProbabilityMeasure F] (hi : Integrable id F)
    {a β : ℝ} (hβ : 0 < β) (hEw : a / β < ∫ w, w ∂F)
    (hsupp : 0 < F (Iio (β * ∫ w, w ∂F))) :
    a < β * ∫ w, w ∂F ∧ β * ∫ w, w ∂F < β * ∫ w, max w (β * ∫ w, w ∂F) ∂F := by
  set c := β * ∫ w, w ∂F with hc
  refine ⟨by rw [div_lt_iff₀ hβ] at hEw; linarith, ?_⟩
  have hsplit : ∀ w : ℝ, max w c = w + max (c - w) 0 := fun w ↦ by
    rcases le_total w c with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hint : Integrable (fun w : ℝ ↦ max (c - w) 0) F :=
    ((integrable_const c).sub hi).sup (integrable_const 0)
  have hpos : 0 < ∫ w, max (c - w) 0 ∂F := by
    refine (integral_pos_iff_support_of_nonneg (f := fun w : ℝ ↦ max (c - w) 0)
      (fun w ↦ le_max_right _ _) hint).2 ?_
    have : Function.support (fun w : ℝ ↦ max (c - w) 0) = Iio c := by
      ext w
      simp only [Function.mem_support, mem_Iio, ne_eq]
      constructor
      · intro h; by_contra hcon; exact h (max_eq_right (by linarith))
      · intro h; rw [max_eq_left (by linarith)]; linarith
    rw [this]; exact hsupp
  simp_rw [hsplit]
  have hadd := integral_add (μ := F) hi hint
  simp only [id] at hadd
  rw [hadd]
  nlinarith

/-- The unemployment rate of Exercise 29.11(c), with rejection probabilities `R₁ = F(w*(1))`,
`R₂ = F(w*(2))` and population growth `n`. -/
noncomputable def ex2911u (n φ₁ φ₂ R₁ R₂ : ℝ) : ℝ :=
  n / (1 + n) * (1 + (φ₁ * R₁ + φ₂ * R₂) / (1 + n) + φ₂ * R₂ * R₁ / (1 + n) ^ 2)

/-- LS, Exercise 29.11(c), p. 1268: with `N_t = N₀(1 + n)ᵗ`, the unemployed at `t` are all
`nN_{t−1}`
newborns, the newborns of `t − 1` of types 1 and 2 who rejected, and those of `t − 2` of type 2
who rejected twice: `U_t = nN_{t−1} + nN_{t−2}(φ₁R₁ + φ₂R₂) + nN_{t−3}φ₂R₂R₁`. The unemployment
rate `U_t/N_t` is the constant `ex2911u`. -/
theorem exercise_29_11_c {n N₀ φ₁ φ₂ R₁ R₂ : ℝ} (hn : 0 < n) (hN : 0 < N₀) (t : ℕ) :
    (n * (N₀ * (1 + n) ^ (t + 2)) + n * (N₀ * (1 + n) ^ (t + 1)) * (φ₁ * R₁ + φ₂ * R₂) +
        n * (N₀ * (1 + n) ^ t) * (φ₂ * R₂ * R₁)) / (N₀ * (1 + n) ^ (t + 3)) =
      ex2911u n φ₁ φ₂ R₁ R₂ := by
  simp only [ex2911u]
  have : (0 : ℝ) < 1 + n := by linarith
  field_simp
  ring

/-- LS, Exercise 29.11(d), p. 1268: redistributing towards wealth raises unemployment: more
type-2 workers (fewer of type 0) raise the rate, and so does moving workers from type 1 to type 2
(since `R₁ ≤ R₂`). -/
theorem exercise_29_11_d {n φ₁ φ₂ φ₂' R₁ R₂ d : ℝ} (hn : 0 < n) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hR : R₁ ≤ R₂) (hφ : φ₂ ≤ φ₂') (hd : 0 ≤ d) :
    ex2911u n φ₁ φ₂ R₁ R₂ ≤ ex2911u n φ₁ φ₂' R₁ R₂ ∧
      ex2911u n φ₁ φ₂ R₁ R₂ ≤ ex2911u n (φ₁ - d) (φ₂ + d) R₁ R₂ := by
  simp only [ex2911u]
  have h1n : 0 < 1 + n := by linarith
  have hk : 0 < n / (1 + n) := by positivity
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ hk.le
    have h1 : (φ₁ * R₁ + φ₂ * R₂) / (1 + n) ≤ (φ₁ * R₁ + φ₂' * R₂) / (1 + n) :=
      div_le_div_of_nonneg_right (by nlinarith) h1n.le
    have h2 : φ₂ * R₂ * R₁ / (1 + n) ^ 2 ≤ φ₂' * R₂ * R₁ / (1 + n) ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hR₂ hR₁]) (by positivity)
    linarith
  · refine mul_le_mul_of_nonneg_left ?_ hk.le
    have h1 : (φ₁ * R₁ + φ₂ * R₂) / (1 + n) ≤ ((φ₁ - d) * R₁ + (φ₂ + d) * R₂) / (1 + n) :=
      div_le_div_of_nonneg_right (by nlinarith) h1n.le
    have h2 : φ₂ * R₂ * R₁ / (1 + n) ^ 2 ≤ (φ₂ + d) * R₂ * R₁ / (1 + n) ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hR₂ hR₁]) (by positivity)
    linarith

/-- LS, Exercise 29.11, extra credit, p. 1268: a type-2 worker is unemployed for one period
(birth) with probability `1 − R₂`, two with `R₂(1 − R₁)` and three with `R₂R₁` (then, as type 0,
accepts surely): the probabilities sum to one and the mean duration is `1 + R₂ + R₂R₁`. -/
theorem exercise_29_11_duration (R₁ R₂ : ℝ) :
    (1 - R₂) + R₂ * (1 - R₁) + R₂ * R₁ = 1 ∧
      1 * (1 - R₂) + 2 * (R₂ * (1 - R₁)) + 3 * (R₂ * R₁) = 1 + R₂ + R₂ * R₁ := by
  constructor <;> ring

end LS.SearchMatchingLotteries
