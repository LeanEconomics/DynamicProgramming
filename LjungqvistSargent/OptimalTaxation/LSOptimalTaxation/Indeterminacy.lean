/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Algebra.BigOperators.Field
import LSOptimalTaxation.Stochastic

/-!
# Indeterminacy of debt and capital taxes (LS §16.9, pp. 681–683)

Ljungqvist and Sargent (LS), §16.9, following Zhu (1992). At a node `sᵗ` the conditional
probabilities are `pc (s :: h) = π_{t+1}(s|sᵗ)`, and prices are (16.8.5b),
`p_t(s|sᵗ) = βπ(s|sᵗ)u_c(sᵗ⁺¹)/u_c(sᵗ)`.

* For any `ε` with `E_t[u_c ε r] = 0` (16.9.1), the policy (16.9.2) leaves unchanged (1) the
  Euler equation (16.8.5c), (2) the market value of the debt issued at `t` and (3) the capital
  tax revenue net of maturing debt in every state (`zh_euler`, `zh_debt_value`,
  `zh_net_revenue`). On the whole tree, the household's budgets (16.8.4), its Euler equations
  and the government's budgets (16.8.3) hold for the new policy iff they hold for the old, so
  the allocation stays a competitive one (`zh_alternative_policy`).
* There are infinitely many such `ε` once two successor states carry nonzero weight
  `π u_c r` (`zh_infinitely_many`), but only `ε = 0` with a single successor state
  (`zh_one_state_unique`).
* Risk-free debt (16.9.3)–(16.9.4) and capital taxes set one period ahead (16.9.5) are the two
  special cases (`eq_16_9_3`, `eq_16_9_4`, `eq_16_9_5`).
-/

namespace LS.OptimalTaxation

variable {S : Type*} [Fintype S]

/-- LS, p. 682, invariance 1: under (16.9.1), `∑ π u_c ε r = 0`, the policy
`τ̂^k = τ^k + ε` (16.9.2b) leaves `E_t{u_c[(1 − τ^k)r + 1 − δ]}`, hence (16.8.5c), unchanged. -/
theorem zh_euler {δ : ℝ} {pc ucs r τ ε : S → ℝ} (h91 : ∑ s, pc s * ucs s * ε s * r s = 0) :
    ∑ s, pc s * ucs s * ((1 - (τ s + ε s)) * r s + 1 - δ) =
      ∑ s, pc s * ucs s * ((1 - τ s) * r s + 1 - δ) := by
  have e : ∀ s, pc s * ucs s * ((1 - (τ s + ε s)) * r s + 1 - δ) =
      pc s * ucs s * ((1 - τ s) * r s + 1 - δ) - pc s * ucs s * ε s * r s := fun s => by ring
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_sub_distrib, h91, sub_zero]

/-- LS, p. 682, invariance 2: under (16.9.1) and the prices (16.8.5b), the debt (16.9.2c)
`b̂ = b + εrk` has the same market value `∑ p b̂ = ∑ p b`. -/
theorem zh_debt_value {β uc kh : ℝ} {pc ucs r ε b p : S → ℝ}
    (hp : ∀ s, p s = β * pc s * ucs s / uc) (h91 : ∑ s, pc s * ucs s * ε s * r s = 0) :
    ∑ s, p s * (b s + ε s * r s * kh) = ∑ s, p s * b s := by
  have e : ∀ s, p s * (b s + ε s * r s * kh) =
      p s * b s + β * kh / uc * (pc s * ucs s * ε s * r s) := fun s => by rw [hp s]; ring
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, ← Finset.mul_sum, h91,
    mul_zero, add_zero]

/-- LS, p. 682, invariance 3: in every state the capital tax revenue net of maturing debt is
unchanged: `τ̂^k r k − b̂ = τ^k r k − b`. -/
theorem zh_net_revenue (τ ε r kh b : ℝ) :
    (τ + ε) * r * kh - (b + ε * r * kh) = τ * r * kh - b := by ring

/-- The capital tax of (16.9.2a,b): `τ̂_0^k = τ_0^k` and `τ̂^k(sᵗ⁺¹) = τ^k(sᵗ⁺¹) + ε(sᵗ⁺¹)`. -/
def zhTau (τ ε : List S → ℝ) : List S → ℝ
  | [] => τ []
  | s :: h => τ (s :: h) + ε (s :: h)

/-- The debt of (16.9.2c): `b̂_0 = b_0` and `b̂(s|sᵗ) = b(s|sᵗ) + ε(sᵗ⁺¹)r(sᵗ⁺¹)k_{t+1}(sᵗ)`. -/
def zhDebt (b ε r kk : List S → ℝ) : List S → ℝ
  | [] => b []
  | s :: h => b (s :: h) + ε (s :: h) * r (s :: h) * kk h

omit [Fintype S] in
/-- The policy (16.9.2) leaves the household's wealth unchanged at every node. -/
theorem zh_wealth (δ k0 : ℝ) (kk τ r b ε : List S → ℝ) (h : List S) :
    stWealth δ k0 kk (zhTau τ ε) r (zhDebt b ε r kk) h = stWealth δ k0 kk τ r b h := by
  cases h with
  | nil => rfl
  | cons s h => simp only [stWealth, stKin, zhTau, zhDebt]; ring

omit [Fintype S] in
/-- The policy (16.9.2) leaves the revenue from capital net of maturing debt unchanged at
every node: `τ̂^k r k − b̂ = τ^k r k − b`. -/
theorem zh_revenue (k0 : ℝ) (kk τ r b ε : List S → ℝ) (h : List S) :
    zhTau τ ε h * r h * stKin k0 kk h - zhDebt b ε r kk h = τ h * r h * stKin k0 kk h - b h := by
  cases h with
  | nil => rfl
  | cons s h => simp only [stKin, zhTau, zhDebt]; ring

/-- LS, p. 682: Zhu's alternative policy. If at every node (16.9.1) holds,
`∑_s π(s|sᵗ)u_c(sᵗ⁺¹)ε(sᵗ⁺¹)r(sᵗ⁺¹) = 0`, and prices are (16.8.5b), then at every node the
household's budget (16.8.4), its Euler equation (16.8.5c) and the government budget (16.8.3)
hold for the policy (16.9.2) iff they hold for the original one: the alternative policy is
feasible and supports the same competitive allocation. -/
theorem zh_alternative_policy {β δ k0 : ℝ} {c kk g y tn pc uc r τ b ε p : List S → ℝ}
    (hp : ∀ s h, p (s :: h) = β * pc (s :: h) * uc (s :: h) / uc h)
    (h91 : ∀ h, ∑ s, pc (s :: h) * uc (s :: h) * ε (s :: h) * r (s :: h) = 0) (h : List S) :
    ((c h + kk h + ∑ s, p (s :: h) * zhDebt b ε r kk (s :: h) =
        y h + stWealth δ k0 kk (zhTau τ ε) r (zhDebt b ε r kk) h) ↔
      (c h + kk h + ∑ s, p (s :: h) * b (s :: h) = y h + stWealth δ k0 kk τ r b h)) ∧
    ((uc h = β * ∑ s, pc (s :: h) * uc (s :: h) * ((1 - zhTau τ ε (s :: h)) * r (s :: h) + 1 - δ))
      ↔ (uc h = β * ∑ s, pc (s :: h) * uc (s :: h) * ((1 - τ (s :: h)) * r (s :: h) + 1 - δ))) ∧
    ((g h = zhTau τ ε h * r h * stKin k0 kk h + tn h +
        ∑ s, p (s :: h) * zhDebt b ε r kk (s :: h) - zhDebt b ε r kk h) ↔
      (g h = τ h * r h * stKin k0 kk h + tn h + ∑ s, p (s :: h) * b (s :: h) - b h)) := by
  have hv : ∑ s, p (s :: h) * zhDebt b ε r kk (s :: h) = ∑ s, p (s :: h) * b (s :: h) := by
    simp only [zhDebt]
    exact zh_debt_value (pc := fun s => pc (s :: h)) (ucs := fun s => uc (s :: h))
      (r := fun s => r (s :: h)) (ε := fun s => ε (s :: h)) (b := fun s => b (s :: h))
      (p := fun s => p (s :: h)) (uc := uc h) (fun s => hp s h) (h91 h)
  have he : ∑ s, pc (s :: h) * uc (s :: h) * ((1 - zhTau τ ε (s :: h)) * r (s :: h) + 1 - δ) =
      ∑ s, pc (s :: h) * uc (s :: h) * ((1 - τ (s :: h)) * r (s :: h) + 1 - δ) := by
    simp only [zhTau]
    exact zh_euler (pc := fun s => pc (s :: h)) (ucs := fun s => uc (s :: h))
      (r := fun s => r (s :: h)) (ε := fun s => ε (s :: h)) (τ := fun s => τ (s :: h)) (h91 h)
  have hr := zh_revenue k0 kk τ r b ε h
  refine ⟨?_, ?_, ?_⟩
  · rw [hv, zh_wealth]
  · rw [he]
  · constructor <;> intro H <;> linarith

/-- LS, p. 682: there are infinitely many processes `ε` satisfying (16.9.1) at a node with two
distinct successor states whose weights `π u_c r` are nonzero: an injective family indexed by
`ℝ`. -/
theorem zh_infinitely_many {wt : S → ℝ} {s1 s2 : S} (hs : s1 ≠ s2)
    (h1 : wt s1 ≠ 0) (h2 : wt s2 ≠ 0) :
    ∃ f : ℝ → S → ℝ, Function.Injective f ∧ ∀ x, ∑ s, wt s * f x s = 0 := by
  classical
  refine ⟨fun x => Pi.single s1 (x / wt s1) - Pi.single s2 (x / wt s2), ?_, fun x => ?_⟩
  · intro x x' hxx
    have := congrFun hxx s1
    simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hs, sub_zero] at this
    field_simp at this
    exact this
  · simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp
    ring

/-- LS, p. 682: with a single successor state of nonzero weight `π u_c r`, (16.9.1) forces
`ε = 0`, so the indeterminacy needs at least two states. -/
theorem zh_one_state_unique {wt ε : Unit → ℝ} (hw : wt () ≠ 0)
    (h91 : ∑ s, wt s * ε s = 0) : ε = 0 := by
  funext u
  simp only [Finset.univ_unique, Finset.sum_singleton] at h91
  have := (mul_eq_zero.1 h91).resolve_left hw
  simpa using this

/-- **(16.9.3)** (LS, p. 682): risk-free debt with the market value of the original
state-contingent debt, `b̄ = E_t[u_c b]/E_t[u_c]`, satisfies `∑ p b̄ = ∑ p b`. -/
theorem eq_16_9_3 {β uc : ℝ} {pc ucs b p : S → ℝ} (huc : uc ≠ 0)
    (hp : ∀ s, p s = β * pc s * ucs s / uc) (hE : ∑ s, pc s * ucs s ≠ 0) :
    ∑ s, p s * ((∑ s', pc s' * ucs s' * b s') / ∑ s', pc s' * ucs s') = ∑ s, p s * b s := by
  simp_rw [hp]
  rw [← Finset.sum_mul]
  have e1 : ∑ s, β * pc s * ucs s / uc = β / uc * ∑ s, pc s * ucs s := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  have e2 : ∑ s, β * pc s * ucs s / uc * b s = β / uc * ∑ s, pc s * ucs s * b s := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  rw [e1, e2]
  field_simp

/-- **(16.9.4)** (LS, p. 682): the capital-tax change `ε = (b̄ − b)/(rk)` offsetting the shift to
risk-free debt satisfies (16.9.1), and the new debt (16.9.2c) is the constant `b̄`. -/
theorem eq_16_9_4 {kh : ℝ} {pc ucs r b : S → ℝ} (hrk : ∀ s, r s * kh ≠ 0)
    (hE : ∑ s, pc s * ucs s ≠ 0) :
    let bbar := (∑ s', pc s' * ucs s' * b s') / ∑ s', pc s' * ucs s'
    (∑ s, pc s * ucs s * ((bbar - b s) / (r s * kh)) * r s = 0) ∧
      ∀ s, b s + (bbar - b s) / (r s * kh) * r s * kh = bbar := by
  intro bbar
  refine ⟨?_, fun s => ?_⟩
  · have hk : kh ≠ 0 := fun h => by
      obtain ⟨s⟩ : Nonempty S := by
        by_contra hne
        rw [not_nonempty_iff] at hne
        exact hE (by simp)
      exact hrk s (by rw [h, mul_zero])
    have e : ∀ s, pc s * ucs s * ((bbar - b s) / (r s * kh)) * r s =
        (pc s * ucs s * bbar - pc s * ucs s * b s) / kh := by
      intro s
      have := hrk s
      have hr : r s ≠ 0 := left_ne_zero_of_mul this
      field_simp
    rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    have : (∑ s, pc s * ucs s) * bbar = ∑ s, pc s * ucs s * b s := by
      simp only [bbar]; field_simp
    rw [this, sub_self, zero_div]
  · have := hrk s
    have hr := left_ne_zero_of_mul this
    have hk := right_ne_zero_of_mul this
    field_simp
    ring

/-- **(16.9.5)** (LS, p. 683): the capital tax set one period ahead,
`τ̄ = E_t[u_c τ^k r]/E_t[u_c r]`, leaves (16.8.5c) unchanged, and `ε = τ̄ − τ^k` satisfies
(16.9.1). -/
theorem eq_16_9_5 {δ : ℝ} {pc ucs r τ : S → ℝ} (hE : ∑ s, pc s * ucs s * r s ≠ 0) :
    let τbar := (∑ s, pc s * ucs s * τ s * r s) / ∑ s, pc s * ucs s * r s
    (∑ s, pc s * ucs s * ((1 - τbar) * r s + 1 - δ) =
        ∑ s, pc s * ucs s * ((1 - τ s) * r s + 1 - δ)) ∧
      ∑ s, pc s * ucs s * (τbar - τ s) * r s = 0 := by
  intro τbar
  have h91 : ∑ s, pc s * ucs s * (τbar - τ s) * r s = 0 := by
    have e : ∀ s, pc s * ucs s * (τbar - τ s) * r s =
        τbar * (pc s * ucs s * r s) - pc s * ucs s * τ s * r s := fun s => by ring
    rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [τbar]
    field_simp
    ring
  refine ⟨?_, h91⟩
  have := zh_euler (δ := δ) (pc := pc) (ucs := ucs) (r := r) (τ := τ)
    (ε := fun s => τbar - τ s) h91
  simpa using this

end LS.OptimalTaxation
