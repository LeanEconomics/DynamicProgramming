/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Function
import LSOptimalTaxation.Primal
import LSOptimalTaxation.Indeterminacy

/-!
# A Ramsey plan under uncertainty and the ex ante capital tax (LS §16.10–§16.11, pp. 683–688)

Ljungqvist and Sargent (LS), §16.10 and §16.11 up to (16.11.6). At a node `sᵗ` the successors'
conditional probabilities are `pc s = π(s|sᵗ)`.

* The first-order condition of the Lagrangian (16.10.3) for `k_{t+1}(sᵗ)` (`ea_J_deriv_k`) and
  the Ramsey conditions (16.10.4a,b) (`eq_16_10_4`).
* The ex ante capital tax (16.11.1) equals (16.9.5) (`eq_16_11_1`); its sign is given by
  (16.11.2) (`eq_16_11_2`); with `H = V_c/u_c` (16.11.3), (16.10.4a) becomes (16.11.4)
  (`eq_16_11_4`), and the sign of the ex ante tax is that of `H − ΓH` (16.11.5)–(16.11.6)
  (`eq_16_11_5`, `eq_16_11_6`). The book leaves implicit that `H > 0` (that is `V_c = θ > 0`):
  with `H < 0` the equivalence (16.11.5) fails (`ea_eq_16_11_5_needs_H_pos`).
* The example of p. 686: for `u = c^{1−σ}/(1−σ) + v(ℓ)`, `V_c/u_c = 1 + Φ(1 − σ)`
  (`ea_crra_H`).
* Footnote 6: the capital bound `k̄` (`ea_capital_bound_concave`, `ea_capital_bound`).
-/

namespace LS.OptimalTaxation

open Filter Topology

variable {S : Type*} [Fintype S]

/-- LS, p. 684: the terms of the Lagrangian (16.10.3) involving `k_{t+1}(sᵗ)`,
`−βᵗπ_t θ_t x + ∑_{s} β^{t+1}π_{t+1}(s)θ_{t+1}(s)[F(x, n_{t+1}(s), s) + (1 − δ)x]`, have the
derivative `βᵗ{−π_tθ_t + β∑ π_{t+1}θ_{t+1}[F_k + 1 − δ]}`; it vanishes iff
`θ_t = β∑_{s}(π_{t+1}/π_t)θ_{t+1}[F_k(sᵗ⁺¹) + 1 − δ]`. -/
theorem ea_J_deriv_k {β δ prh θ x : ℝ} {pr θs Fks : S → ℝ} {G : S → ℝ → ℝ} (hβ : 0 < β)
    (hpr : 0 < prh) (t : ℕ) (hG : ∀ s, HasDerivAt (G s) (Fks s) x) :
    HasDerivAt (fun y => β ^ t * prh * θ * (-y) +
        ∑ s, β ^ (t + 1) * pr s * θs s * (G s y + (1 - δ) * y))
      (β ^ t * (-(prh * θ) + β * ∑ s, pr s * θs s * (Fks s + 1 - δ))) x ∧
    (β ^ t * (-(prh * θ) + β * ∑ s, pr s * θs s * (Fks s + 1 - δ)) = 0 ↔
      θ = β * ∑ s, pr s / prh * θs s * (Fks s + 1 - δ)) := by
  constructor
  · have h1 : HasDerivAt (fun y => β ^ t * prh * θ * (-y)) (β ^ t * prh * θ * (-1)) x :=
      ((hasDerivAt_id' x).neg).const_mul _
    have h2 : HasDerivAt (fun y => ∑ s, β ^ (t + 1) * pr s * θs s * (G s y + (1 - δ) * y))
        (∑ s, β ^ (t + 1) * pr s * θs s * (Fks s + (1 - δ) * 1)) x := by
      refine HasDerivAt.fun_sum fun s _ => ?_
      exact ((hG s).add ((hasDerivAt_id' x).const_mul (1 - δ))).const_mul _
    convert h1.add h2 using 1
    have e : ∑ s, β ^ (t + 1) * pr s * θs s * (Fks s + (1 - δ) * 1) =
        β ^ t * (β * ∑ s, pr s * θs s * (Fks s + 1 - δ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [e]
    ring
  · have hb : β ^ t ≠ 0 := pow_ne_zero _ hβ.ne'
    have e : β * ∑ s, pr s / prh * θs s * (Fks s + 1 - δ) =
        (β * ∑ s, pr s * θs s * (Fks s + 1 - δ)) / prh := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ => by field_simp
    rw [e, mul_eq_zero, or_iff_right hb, eq_div_iff hpr.ne']
    constructor <;> intro h <;> linarith

/-- **(16.10.4a,b)** (LS, p. 684): for `t ≥ 1`, with `θ_t = V_c(sᵗ)` at the node and its
successors, the first-order conditions give
`V_c(sᵗ) = βE_t{V_c(sᵗ⁺¹)[F_k(sᵗ⁺¹) + 1 − δ]}` and `V_n(sᵗ) = −V_c(sᵗ)F_n(sᵗ)`. -/
theorem eq_16_10_4 {β δ θ Vc Vn Fn : ℝ} {pc θs Vcs Fks : S → ℝ} (hc : Vc = θ)
    (hcs : ∀ s, Vcs s = θs s) (hk : θ = β * ∑ s, pc s * θs s * (Fks s + 1 - δ))
    (hn : Vn = -θ * Fn) :
    Vc = β * ∑ s, pc s * Vcs s * (Fks s + 1 - δ) ∧ Vn = -Vc * Fn := by
  subst hc
  simp_rw [hcs]
  exact ⟨hk, hn⟩

/-- **(16.11.1)** (LS, p. 685): with the prices (16.8.5b), the ex ante capital tax
`∑ p τ^k r / ∑ p r` equals (16.9.5), `E_t[u_c τ^k r]/E_t[u_c r]`. -/
theorem eq_16_11_1 {β uc : ℝ} {pc ucs r τ p : S → ℝ} (hβ : β ≠ 0) (huc : uc ≠ 0)
    (hp : ∀ s, p s = β * pc s * ucs s / uc) :
    (∑ s, p s * τ s * r s) / ∑ s, p s * r s =
      (∑ s, pc s * ucs s * τ s * r s) / ∑ s, pc s * ucs s * r s := by
  have e1 : ∑ s, p s * τ s * r s = β / uc * ∑ s, pc s * ucs s * τ s * r s := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [hp s]; ring
  have e2 : ∑ s, p s * r s = β / uc * ∑ s, pc s * ucs s * r s := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [hp s]; ring
  rw [e1, e2, mul_div_mul_left _ _ (div_ne_zero hβ huc)]

/-- **(16.11.2)** (LS, p. 687): with the prices (16.8.5b), `r = F_k` (16.8.11a), the
no-arbitrage condition (16.8.6) and positive market value of capital income `∑ p r > 0`, the ex
ante tax `τ̄ = ∑ p τ r/∑ p r` is `≥ 0` iff `u_c(sᵗ) ≤ βE_t{u_c[F_k + 1 − δ]}`, and `≤ 0` iff the
reverse inequality holds. -/
theorem eq_16_11_2 {β δ uc : ℝ} {pc ucs Fk τ p : S → ℝ} (huc : 0 < uc)
    (hp : ∀ s, p s = β * pc s * ucs s / uc) (hpr : 0 < ∑ s, p s * Fk s)
    (hna : 1 = ∑ s, p s * ((1 - τ s) * Fk s + 1 - δ)) :
    (0 ≤ (∑ s, p s * τ s * Fk s) / ∑ s, p s * Fk s ↔
        uc ≤ β * ∑ s, pc s * ucs s * (Fk s + 1 - δ)) ∧
      ((∑ s, p s * τ s * Fk s) / ∑ s, p s * Fk s ≤ 0 ↔
        β * ∑ s, pc s * ucs s * (Fk s + 1 - δ) ≤ uc) := by
  have e1 : ∑ s, p s * τ s * Fk s = ∑ s, p s * (Fk s + 1 - δ) - 1 := by
    have : ∑ s, p s * τ s * Fk s =
        ∑ s, p s * (Fk s + 1 - δ) - ∑ s, p s * ((1 - τ s) * Fk s + 1 - δ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [this, ← hna]
  have e2 : ∑ s, p s * (Fk s + 1 - δ) = (β * ∑ s, pc s * ucs s * (Fk s + 1 - δ)) / uc := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by rw [hp s]; ring
  rw [e1, e2]
  constructor
  · rw [div_nonneg_iff]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · rw [sub_nonneg, one_le_div huc] at h; exact h
      · exact absurd h (not_le.2 hpr)
    · intro h
      left
      exact ⟨by rw [sub_nonneg, one_le_div huc]; exact h, hpr.le⟩
  · rw [div_nonpos_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd h (not_le.2 hpr)
      · rw [sub_nonpos, div_le_one huc] at h; exact h
    · intro h
      right
      exact ⟨by rw [sub_nonpos, div_le_one huc]; exact h, hpr.le⟩

/-- **(16.11.3)–(16.11.4)** (LS, p. 687): with `H = V_c/u_c`, i.e. `V_c = Hu_c`, the Ramsey
condition (16.10.4a) reads `u_c(sᵗ)H(sᵗ) = βE_t{u_c(sᵗ⁺¹)H(sᵗ⁺¹)[F_k(sᵗ⁺¹) + 1 − δ]}`. -/
theorem eq_16_11_4 {β δ uc H Vc : ℝ} {pc ucs Hs Vcs Fks : S → ℝ} (hH : Vc = H * uc)
    (hHs : ∀ s, Vcs s = Hs s * ucs s) (h104 : Vc = β * ∑ s, pc s * Vcs s * (Fks s + 1 - δ)) :
    uc * H = β * ∑ s, pc s * ucs s * Hs s * (Fks s + 1 - δ) := by
  rw [mul_comm, ← hH, h104]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by rw [hHs s]; ring

/-- **(16.11.5)** (LS, p. 687): given (16.11.4), with `ω = u_c[F_k + 1 − δ]`, `E_tω > 0`,
`β > 0` and `H(sᵗ) > 0`: `u_c ≤ βE_tω` iff `H ≥ E_t[ωH]/E_tω`, and `u_c ≥ βE_tω` iff
`H ≤ E_t[ωH]/E_tω`. -/
theorem eq_16_11_5 {β uc H : ℝ} {pc ω Hs : S → ℝ} (hβ : 0 < β) (hH : 0 < H)
    (hω : 0 < ∑ s, pc s * ω s) (h114 : uc * H = β * ∑ s, pc s * ω s * Hs s) :
    (uc ≤ β * ∑ s, pc s * ω s ↔ (∑ s, pc s * ω s * Hs s) / ∑ s, pc s * ω s ≤ H) ∧
      (β * ∑ s, pc s * ω s ≤ uc ↔ H ≤ (∑ s, pc s * ω s * Hs s) / ∑ s, pc s * ω s) := by
  have hY : ∑ s, pc s * ω s * Hs s = uc * H / β := by rw [h114]; field_simp
  rw [hY, div_le_iff₀ hω, le_div_iff₀ hω, div_le_iff₀ hβ, le_div_iff₀ hβ]
  constructor
  · constructor
    · intro h; nlinarith
    · intro h; nlinarith
  · constructor
    · intro h; nlinarith
    · intro h; nlinarith

/-- **(16.11.6)** (LS, p. 687): combining (16.11.2) and (16.11.5): the ex ante capital tax is
`≥ 0` iff `H ≥ ΓH`, and `≤ 0` iff `H ≤ ΓH`, where `ΓH = E_t[ωH]/E_tω` and
`ω = u_c[F_k + 1 − δ]`. -/
theorem eq_16_11_6 {β δ uc H : ℝ} {pc ucs Fk τ p Hs : S → ℝ} (hβ : 0 < β) (huc : 0 < uc)
    (hH : 0 < H) (hp : ∀ s, p s = β * pc s * ucs s / uc) (hpr : 0 < ∑ s, p s * Fk s)
    (hna : 1 = ∑ s, p s * ((1 - τ s) * Fk s + 1 - δ))
    (hω : 0 < ∑ s, pc s * (ucs s * (Fk s + 1 - δ)))
    (h114 : uc * H = β * ∑ s, pc s * ucs s * Hs s * (Fk s + 1 - δ)) :
    (0 ≤ (∑ s, p s * τ s * Fk s) / ∑ s, p s * Fk s ↔
        (∑ s, pc s * (ucs s * (Fk s + 1 - δ)) * Hs s) /
          ∑ s, pc s * (ucs s * (Fk s + 1 - δ)) ≤ H) ∧
      ((∑ s, p s * τ s * Fk s) / ∑ s, p s * Fk s ≤ 0 ↔
        H ≤ (∑ s, pc s * (ucs s * (Fk s + 1 - δ)) * Hs s) /
          ∑ s, pc s * (ucs s * (Fk s + 1 - δ))) := by
  have h2 := eq_16_11_2 (δ := δ) huc hp hpr hna
  have h114' : uc * H = β * ∑ s, pc s * (ucs s * (Fk s + 1 - δ)) * Hs s := by
    rw [h114]; congr 1; exact Finset.sum_congr rfl fun s _ => by ring
  have h5 := eq_16_11_5 hβ hH hω h114'
  have e : ∑ s, pc s * ucs s * (Fk s + 1 - δ) = ∑ s, pc s * (ucs s * (Fk s + 1 - δ)) :=
    Finset.sum_congr rfl fun s _ => by ring
  rw [e] at h2
  exact ⟨h2.1.trans h5.1, h2.2.trans h5.2⟩

/-- LS, (16.11.5), p. 687: the step needs `H(sᵗ) > 0`. With one successor state, `β = 1`,
`u_c = 1`, `ω = 2`, `H(sᵗ⁺¹) = −1` and `H(sᵗ) = −2` (16.11.4) holds and `u_c < βE_tω`, yet
`H < E_t[ωH]/E_tω`. -/
theorem ea_eq_16_11_5_needs_H_pos :
    let pc : Unit → ℝ := fun _ => 1
    let ω : Unit → ℝ := fun _ => 2
    let Hs : Unit → ℝ := fun _ => -1
    (1 : ℝ) * (-2) = 1 * ∑ s, pc s * ω s * Hs s ∧ (1 : ℝ) < 1 * ∑ s, pc s * ω s ∧
      ¬ ((∑ s, pc s * ω s * Hs s) / ∑ s, pc s * ω s ≤ -2) := by
  norm_num

/-- LS, p. 686: for `u(c, ℓ) = c^{1−σ}/(1 − σ) + v(ℓ)` (`u_c = c^{−σ}`, `u_ℓ = v'(ℓ)`), the
function `V` of (16.10.2) has `V_c = c^{−σ}[1 + Φ(1 − σ)]`, so `V_c/u_c = 1 + Φ(1 − σ)` is
constant (the `Λ` of Proposition 2). -/
theorem ea_crra_H {σ Φ x m : ℝ} {v v' : ℝ → ℝ} (hσ : σ ≠ 1) (hx : 0 < x) :
    HasDerivAt (fun y => prV (fun c l => c ^ (1 - σ) / (1 - σ) + v l) (fun c _ => c ^ (-σ))
        (fun _ l => v' l) Φ y m) (x ^ (-σ) * (1 + Φ * (1 - σ))) x ∧
      x ^ (-σ) * (1 + Φ * (1 - σ)) / x ^ (-σ) = 1 + Φ * (1 - σ) := by
  have hσ' : 1 - σ ≠ 0 := sub_ne_zero.2 (Ne.symm hσ)
  have hxσ : 0 < x ^ (-σ) := Real.rpow_pos_of_pos hx _
  refine ⟨?_, by field_simp⟩
  have h1 := Real.hasDerivAt_rpow_const (x := x) (p := 1 - σ) (Or.inl hx.ne')
  have h2 := Real.hasDerivAt_rpow_const (x := x) (p := -σ) (Or.inl hx.ne')
  have h3 := ((h1.div_const (1 - σ)).add_const (v (1 - m))).add
    ((((h2.mul (hasDerivAt_id' x)).sub_const (v' (1 - m) * m))).const_mul Φ)
  unfold prV
  convert h3 using 1
  have e1 : x ^ (1 - σ - 1) = x ^ (-σ) := by congr 1; ring
  have e2 : x ^ (-σ - 1) = x ^ (-σ) / x := Real.rpow_sub_one hx.ne' _
  rw [e1, e2]
  field_simp
  ring

/-- LS, footnote 6, p. 685: if `f = F(·, 1, s)` is concave on `[0, ∞)` with `f(0) ≥ 0` and
`f(k̄(s)) = δk̄(s)`, `k̄(s) > 0`, then `f(k) ≤ δk` for all `k ≥ k̄(s)`. -/
theorem ea_capital_bound_concave {f : ℝ → ℝ} {δ kb : ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (h0 : 0 ≤ f 0) (hkb : 0 < kb) (hfix : f kb = δ * kb) {k : ℝ} (hk : kb ≤ k) :
    f k ≤ δ * k := by
  have hk0 : 0 < k := lt_of_lt_of_le hkb hk
  have ha : 0 ≤ kb / k := by positivity
  have hb : 0 ≤ 1 - kb / k := by rw [sub_nonneg, div_le_one hk0]; exact hk
  have hc := hf.2 (Set.mem_Ici.2 hk0.le) (Set.mem_Ici.2 le_rfl) ha hb (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero] at hc
  have e : kb / k * k = kb := by field_simp
  rw [e, hfix] at hc
  have : kb / k * f k ≤ δ * kb := by nlinarith
  have h2 : f k = k / kb * (kb / k * f k) := by field_simp
  rw [h2]
  calc k / kb * (kb / k * f k) ≤ k / kb * (δ * kb) := by
        exact mul_le_mul_of_nonneg_left this (by positivity)
    _ = δ * k := by field_simp

/-- LS, footnote 6, p. 685: `k̄` bounds the capital stock. If `F` is nondecreasing in `k` and
in `n`, `F(k, 1, s) ≤ δk` for `k ≥ k̄` (as `ea_capital_bound_concave` gives for
`k̄ ≥ k̄(s)`), `δ ≤ 1`, and the allocation is feasible with `c, g ≥ 0`, `n ≤ 1`, then `k ≤ k̄`
implies `k' ≤ k̄`. -/
theorem ea_capital_bound {F : ℝ → ℝ → ℝ} {δ kb k n c g k' : ℝ} (hδ : δ ≤ 1)
    (hmk : ∀ x y m, x ≤ y → F x m ≤ F y m) (hmn : ∀ x m m', m ≤ m' → F x m ≤ F x m')
    (hb : F kb 1 ≤ δ * kb) (hk : k ≤ kb) (hn : n ≤ 1) (hc : 0 ≤ c) (hg : 0 ≤ g)
    (hfeas : c + g + k' = F k n + (1 - δ) * k) : k' ≤ kb := by
  have h1 : F k n ≤ F kb 1 := (hmn k n 1 hn).trans (hmk k kb 1 hk)
  have h2 : (1 - δ) * k ≤ (1 - δ) * kb := mul_le_mul_of_nonneg_left hk (by linarith)
  linarith

end LS.OptimalTaxation
