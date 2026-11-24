/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# The stationary interest rate lies below the time-preference rate

Heer and Maußner (HM), p. 445 and p. 463. The book states on p. 463 that "the risk-free rate is
strictly less than the time preference rate in a heterogeneous agent economy with incomplete
insurance markets", but on p. 445 that "Huggett and Ospina (2001) show that the stationary
interest rate is always *larger*", and it reports for Example 8.4.1 an equilibrium with
`β(1 + (1 − τ)r) = 1.000016 ≥ 1`, attributed to round-off. The correct statement is
`β(1 + (1 − τ)r) < 1`, proved here for stationary distributions with finite support
(the discretised distributions of §8.4) in an economy with a Markov income chain whose
transition probabilities are all positive (Example 8.4.1 and Huggett's economy of §8.5):

* the stationarity condition (8.38)/(8.52) in test-function form (`IsStationaryFin`), and the
  support is closed under transitions (`stationaryFin_closed`);
* integrating the Euler inequality `u′(c(x)) ≥ βR E[u′(c(x′)) | x]` (which holds for
  constrained and unconstrained agents alike, (8.31)) against the stationary distribution gives
  `βR ≤ 1` (`stationary_beta_R_le_one`);
* if income is not constant across states, `βR < 1` (`stationary_beta_R_lt_one`). Proof: if
  `βR = 1` every Euler inequality binds, the marginal utility is a martingale, and the
  stationarity of `m²` forces `m(x′) = m(x)` along every transition; then consumption is constant
  along paths, and since `R = 1/β > 1` the asset orbit of an agent who stays in income state `e`
  is the orbit of an expanding affine map inside a finite set, so next-period assets equal the
  fixed point `(κc̄ − y(e))/(R − 1)` for every `e`, forcing `y` constant.
* a concrete economy satisfying all hypotheses (`stationary_beta_R_instance`).

The budget is `a′ = Ra + y(ε) − κc`: `κ = 1`, `R = 1 + (1 − τ)r` for (8.30); `κ = R = 1/q`,
`y = Re` for (8.49). This is the finite-state counterpart of Miao's `ay_beta_R_lt_one`
(iid income, general measures), which does not cover Markov income.
-/

namespace HM.StationaryDistributions

open Finset Filter

variable {E : Type*} [Fintype E]

/-- HM, (8.38), p. 435 and (8.52), p. 458: the finitely supported distribution `f` on `D` is
stationary for the employment chain `p` and the asset policy `a′`: for every test function
`g`, `Σ_{z∈D} f(z)g(z) = Σ_{x∈D} f(x) Σ_{ε′} p(ε, ε′) g(ε′, a′(x))`. -/
def IsStationaryFin (p : E → E → ℝ) (a' : E × ℝ → ℝ) (D : Finset (E × ℝ)) (f : E × ℝ → ℝ) :
    Prop :=
  ∀ g : E × ℝ → ℝ, ∑ z ∈ D, f z * g z = ∑ x ∈ D, f x * ∑ e', p x.1 e' * g (e', a' x)

/-- The support of a stationary distribution is closed: if `x ∈ D` and `p(ε, ε′) > 0`, then
`(ε′, a′(x)) ∈ D`. -/
theorem stationaryFin_closed {p : E → E → ℝ} {a' : E × ℝ → ℝ} {D : Finset (E × ℝ)}
    {f : E × ℝ → ℝ} (hp : ∀ e e', 0 ≤ p e e') (hf : ∀ x ∈ D, 0 < f x)
    (hst : IsStationaryFin p a' D f) {x : E × ℝ} (hx : x ∈ D) {e' : E} (he : 0 < p x.1 e') :
    (e', a' x) ∈ D := by
  classical
  by_contra hnot
  have h := hst fun z => if z = (e', a' x) then 1 else 0
  have hL : ∑ z ∈ D, f z * (if z = (e', a' x) then (1 : ℝ) else 0) = 0 :=
    sum_eq_zero fun z hz => by
      have : z ≠ (e', a' x) := fun h => hnot (h ▸ hz)
      simp [this]
  have hterm : ∀ w ∈ D, 0 ≤ f w * ∑ e'', p w.1 e'' *
      (if ((e'', a' w) : E × ℝ) = (e', a' x) then (1 : ℝ) else 0) := fun w hw =>
    mul_nonneg (hf w hw).le (sum_nonneg fun e'' _ =>
      mul_nonneg (hp _ _) (by split_ifs <;> norm_num))
  have hx' : 0 < f x * ∑ e'', p x.1 e'' *
      (if ((e'', a' x) : E × ℝ) = (e', a' x) then (1 : ℝ) else 0) := by
    refine mul_pos (hf x hx) ?_
    rw [sum_eq_single e']
    · simp [he]
    · intro b _ hb
      have : ((b, a' x) : E × ℝ) ≠ (e', a' x) := fun h => hb (Prod.ext_iff.1 h).1
      simp [this]
    · simp
  have := single_le_sum hterm hx
  linarith

/-- HM, (8.31) integrated against (8.38): if `m > 0` on the support and the Euler inequality
`m(x) ≥ βR Σ_{ε′} p(ε, ε′) m(ε′, a′(x))` holds on `D`, then `βR ≤ 1`. -/
theorem stationary_beta_R_le_one {p : E → E → ℝ} {a' : E × ℝ → ℝ} {D : Finset (E × ℝ)}
    {f m : E × ℝ → ℝ} {β R : ℝ} (hf : ∀ x ∈ D, 0 < f x) (hD : D.Nonempty)
    (hst : IsStationaryFin p a' D f) (hm : ∀ x ∈ D, 0 < m x)
    (heul : ∀ x ∈ D, β * R * ∑ e', p x.1 e' * m (e', a' x) ≤ m x) :
    β * R ≤ 1 := by
  have hpos : 0 < ∑ x ∈ D, f x * m x := sum_pos (fun x hx => mul_pos (hf x hx) (hm x hx)) hD
  have hle : β * R * ∑ x ∈ D, f x * m x ≤ ∑ x ∈ D, f x * m x := by
    nth_rewrite 1 [hst m]
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [show β * R * (f x * ∑ e', p x.1 e' * m (e', a' x)) =
      f x * (β * R * ∑ e', p x.1 e' * m (e', a' x)) by ring]
    exact mul_le_mul_of_nonneg_left (heul x hx) (hf x hx).le
  by_contra h
  have : ∑ x ∈ D, f x * m x < β * R * ∑ x ∈ D, f x * m x := by
    nlinarith
  linarith

/-- A sequence `s` with `s (n + 1) = R s n + b`, `R > 1`, that stays bounded is constant at the
fixed point: `s 0 = b/(1 − R)`. -/
theorem affine_orbit_bounded {R b M : ℝ} {s : ℕ → ℝ} (hR : 1 < R)
    (hs : ∀ n, s (n + 1) = R * s n + b) (hM : ∀ n, |s n| ≤ M) :
    s 0 = b / (1 - R) := by
  set q := b / (1 - R) with hq
  have h1R : (1 - R) ≠ 0 := by linarith
  have hgeo : ∀ n, s n - q = R ^ n * (s 0 - q) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hs, pow_succ]
      have : q = R * q + b := by rw [hq]; field_simp; ring
      linear_combination R * ih + (-1 : ℝ) * this
  by_contra hne
  have hd : 0 < |s 0 - q| := abs_pos.2 (sub_ne_zero.2 hne)
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hR).eventually_gt_atTop ((M + |q| + 1) / |s 0 - q|)
  obtain ⟨n, hn⟩ := ht.exists
  have h1 : M + |q| + 1 < R ^ n * |s 0 - q| := by
    rwa [div_lt_iff₀ hd] at hn
  have h2 : R ^ n * |s 0 - q| = |s n - q| := by
    rw [hgeo n, abs_mul, abs_of_pos (pow_pos (by linarith : (0 : ℝ) < R) n)]
  have h3 : |s n - q| ≤ |s n| + |q| := by
    have := abs_sub (s n) q
    linarith
  linarith [hM n]

/-- HM, p. 463 (and the correction of p. 445): **in a stationary distribution with finite
support, `β(1 + r) < 1`.** The income chain `p` has all transition probabilities positive,
income `y` is not constant, the budget is `a′ = Ra + y(ε) − κc`, marginal utility `μ` is
positive and injective on `(0, ∞)`, consumption is positive on `D`, and the Euler inequality
`μ(c(x)) ≥ βR Σ p(ε, ε′) μ(c(ε′, a′(x)))` holds on `D`. -/
theorem stationary_beta_R_lt_one {p : E → E → ℝ} {a' c : E × ℝ → ℝ} {y : E → ℝ}
    {D : Finset (E × ℝ)} {f : E × ℝ → ℝ} {μ : ℝ → ℝ} {β R κ : ℝ}
    (hp : ∀ e e', 0 < p e e') (hp1 : ∀ e, ∑ e', p e e' = 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hf : ∀ x ∈ D, 0 < f x) (hD : D.Nonempty) (hst : IsStationaryFin p a' D f)
    (hbud : ∀ x ∈ D, a' x = R * x.2 + y x.1 - κ * c x)
    (hc : ∀ x ∈ D, 0 < c x) (hμ : ∀ x, 0 < x → 0 < μ x) (hinj : Set.InjOn μ (Set.Ioi 0))
    (heul : ∀ x ∈ D, β * R * ∑ e', p x.1 e' * μ (c (e', a' x)) ≤ μ (c x))
    (hy : ∃ e₁ e₂, y e₁ ≠ y e₂) :
    β * R < 1 := by
  set m : E × ℝ → ℝ := fun x => μ (c x) with hmdef
  have hm : ∀ x ∈ D, 0 < m x := fun x hx => hμ _ (hc x hx)
  have hle := stationary_beta_R_le_one hf hD hst hm heul
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  exfalso
  have hcl : ∀ x ∈ D, ∀ e', (e', a' x) ∈ D := fun x hx e' =>
    stationaryFin_closed (fun e e' => (hp e e').le) hf hst hx (hp x.1 e')
  -- every Euler inequality binds
  have hbind : ∀ x ∈ D, ∑ e', p x.1 e' * m (e', a' x) = m x := by
    have hsum : ∑ x ∈ D, f x * (m x - ∑ e', p x.1 e' * m (e', a' x)) = 0 := by
      simp only [mul_sub, sum_sub_distrib]
      rw [← hst m]; ring
    have hnn : ∀ x ∈ D, 0 ≤ f x * (m x - ∑ e', p x.1 e' * m (e', a' x)) := fun x hx => by
      have := heul x hx
      rw [heq, one_mul] at this
      exact mul_nonneg (hf x hx).le (by linarith)
    intro x hx
    have := (sum_eq_zero_iff_of_nonneg hnn).1 hsum x hx
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (hf x hx).ne'
    · linarith
  -- the variance of marginal utility along transitions vanishes
  have hvar : ∑ x ∈ D, f x * ∑ e', p x.1 e' * (m (e', a' x) - m x) ^ 2 = 0 := by
    have e1 : ∀ x ∈ D, f x * ∑ e', p x.1 e' * (m (e', a' x) - m x) ^ 2 =
        f x * ∑ e', p x.1 e' * (m (e', a' x)) ^ 2 - f x * (m x) ^ 2 := fun x hx => by
      have hexp : ∑ e', p x.1 e' * (m (e', a' x) - m x) ^ 2 =
          ∑ e', p x.1 e' * (m (e', a' x)) ^ 2 - 2 * m x * ∑ e', p x.1 e' * m (e', a' x) +
            (m x) ^ 2 * ∑ e', p x.1 e' := by
        simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun e' _ => ?_
        ring
      rw [hexp, hbind x hx, hp1]
      ring
    rw [sum_congr rfl e1, sum_sub_distrib, ← hst fun z => (m z) ^ 2]
    simp
  have hzero : ∀ x ∈ D, ∀ e', m (e', a' x) = m x := by
    intro x hx e'
    have hnn : ∀ w ∈ D, 0 ≤ f w * ∑ e', p w.1 e' * (m (e', a' w) - m w) ^ 2 := fun w hw =>
      mul_nonneg (hf w hw).le (sum_nonneg fun _ _ => mul_nonneg (hp _ _).le (sq_nonneg _))
    have h1 := (sum_eq_zero_iff_of_nonneg hnn).1 hvar x hx
    have h2 : ∑ e'', p x.1 e'' * (m (e'', a' x) - m x) ^ 2 = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h (hf x hx).ne'
      · exact h
    have h3 := (sum_eq_zero_iff_of_nonneg fun e'' _ =>
      mul_nonneg (hp x.1 e'').le (sq_nonneg (m (e'', a' x) - m x))).1 h2 e' (mem_univ _)
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h (hp x.1 e').ne'
    · nlinarith [sq_nonneg (m (e', a' x) - m x)]
  -- consumption is constant along transitions
  have hcon : ∀ x ∈ D, ∀ e', c (e', a' x) = c x := fun x hx e' =>
    hinj (hc _ (hcl x hx e')) (hc x hx) (hzero x hx e')
  have hR : 1 < R := by
    by_contra h
    have : β * R < 1 := by nlinarith
    linarith
  obtain ⟨x0, hx0⟩ := hD
  -- next-period assets equal the fixed point of the always-`e` orbit
  have hfix : ∀ e, a' x0 = (y e - κ * c x0) / (1 - R) := by
    intro e
    let z : ℕ → E × ℝ := fun n => Nat.rec (e, a' x0) (fun _ w => (e, a' w)) n
    have hz0 : z 0 = (e, a' x0) := rfl
    have hzs : ∀ n, z (n + 1) = (e, a' (z n)) := fun _ => rfl
    have hzD : ∀ n, z n ∈ D ∧ c (z n) = c x0 := by
      intro n
      induction n with
      | zero => exact ⟨hz0 ▸ hcl x0 hx0 e, hz0 ▸ hcon x0 hx0 e⟩
      | succ n ih =>
        rw [hzs]
        exact ⟨hcl _ ih.1 e, (hcon _ ih.1 e).trans ih.2⟩
    have hrec : ∀ n, (z (n + 1)).2 = R * (z n).2 + (y e - κ * c x0) := fun n => by
      rw [hzs]
      have h1 := hbud (z n) (hzD n).1
      have h2 : (z n).1 = e := by
        cases n with
        | zero => rfl
        | succ n => rfl
      simp only
      rw [h1, h2, (hzD n).2]
      ring
    have hbd : ∀ n, |(z n).2| ≤ ∑ w ∈ D, |w.2| := fun n =>
      single_le_sum (f := fun w : E × ℝ => |w.2|) (fun _ _ => abs_nonneg _) (hzD n).1
    have := affine_orbit_bounded hR hrec hbd
    rwa [hz0] at this
  obtain ⟨e₁, e₂, hne⟩ := hy
  have h1 := hfix e₁
  have h2 := hfix e₂
  have h1R : (1 - R) ≠ 0 := by linarith
  rw [h1] at h2
  field_simp at h2
  exact hne (by linarith)

/-- The hypotheses of `stationary_beta_R_lt_one` are satisfiable: two income states
`y = (1, 2)`, `p ≡ 1/2`, every agent at the borrowing limit `a = 0` consuming his income
(`κ = 1`, `R = 1`, `a′ = 0`), `f = 1/2` on `D = {(0, 0), (1, 0)}`, `μ(c) = 1/c`, `β = 1/2`:
the distribution is stationary and the Euler inequality holds (here `βR = 1/2 < 1`). -/
theorem stationary_beta_R_instance :
    IsStationaryFin (fun _ _ : Fin 2 => (1 / 2 : ℝ)) (fun _ => 0)
      ({((0 : Fin 2), (0 : ℝ)), ((1 : Fin 2), (0 : ℝ))} : Finset (Fin 2 × ℝ))
      (fun _ => 1 / 2) ∧
    (∀ x ∈ ({((0 : Fin 2), (0 : ℝ)), ((1 : Fin 2), (0 : ℝ))} : Finset (Fin 2 × ℝ)),
      (fun _ : Fin 2 × ℝ => (0 : ℝ)) x = 1 * x.2 + ![1, 2] x.1 - 1 * ![(1 : ℝ), 2] x.1) ∧
    (∀ x ∈ ({((0 : Fin 2), (0 : ℝ)), ((1 : Fin 2), (0 : ℝ))} : Finset (Fin 2 × ℝ)),
      (1 / 2 : ℝ) * 1 * ∑ e' : Fin 2, (1 / 2 : ℝ) * (1 / ![(1 : ℝ), 2] e') ≤
        1 / ![(1 : ℝ), 2] x.1) := by
  refine ⟨fun g => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [sum_pair (by simp), sum_pair (by simp)]
    simp only [Fin.sum_univ_two]
    ring
  · simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp
  · simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> norm_num [Fin.sum_univ_two]

end HM.StationaryDistributions
