/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import LSFiscalMonetaryInflation.Doctrines

/-!
# An example of exchange rate (in)determinacy (LS §27.4, pp. 1143–1147)

Ljungqvist and Sargent (LS), §27.4. Two symmetric countries (27.4.1) with no purchases and no
debt hand their seigniorage to their households (27.4.2). A sunspot with three equally likely
values selects `e ∈ {0, 1, ∞}`.

* (27.4.2): `−τ_i = x_i = εM_{it}/p_{it}` (`eq_27_4_2`).
* §27.4.1, trading after the sunspot: the households of the country with the valued currency
  are richer. Model the after-sunspot outcome as state-contingent real endowments
  `(y/2 + δ, y/2, y/2 − δ)` for country 1 and the mirror image for country 2 (`sunEndow`).
  Trading before the sunspot in complete contingent-claim markets, the prices `q_s = 1/3` and
  perfect pooling `c = y/2` in every state form an Arrow–Debreu equilibrium for any concave
  increasing utility (`sun_endow_clear`, `sun_pooling_budget`, `sun_pooling_optimal`), and
  pooling is ex ante at least as good as the after-sunspot outcome
  (`sun_pooling_dominates`).
* §27.4.2, the fiscal theory: with `M_{10} = M_{20}` and the targets
  `x₁ = x₂ = (1/2) f(1/(1 + ε))(1 − 1/(1 + ε)) > 0`, the targets exhaust world seigniorage and
  the only consistent exchange rate is `e = 1` (`sun_ftpl_targets`, `sun_ftpl_e_one`); a
  worthless currency cannot deliver a positive real seigniorage target (`sun_ftpl_worthless`).
-/

namespace LS.FiscalMonetaryInflation

/-- LS, (27.4.2), p. 1143: with `M_{i,t+1} = (1 + ε)M_{it}`, government `i`'s budget is
`−τ_i = (M_{i,t+1} − M_{it})/p_{it} = εM_{it}/p_{it}`. -/
theorem eq_27_4_2 {ε τ M0 M1 p : ℝ} (hM : M1 = (1 + ε) * M0) (h : -τ = (M1 - M0) / p) :
    -τ = ε * M0 / p := by
  rw [h, hM]; ring

/-- The after-sunspot real endowments of §27.4.1: in state `0` (`e = 0`, currency 2 worthless)
country 1 is richer by `δ`, in state `1` (`e = 1`) the countries are equal, in state `2`
(`e = ∞`) country 2 is richer by `δ`. -/
noncomputable def sunEndow (y δ : ℝ) : Fin 2 → Fin 3 → ℝ :=
  ![![y / 2 + δ, y / 2, y / 2 - δ], ![y / 2 - δ, y / 2, y / 2 + δ]]

/-- LS, §27.4.1: in every sunspot state the two countries' endowments add up to world output
`y` (`c₁ + c₂ = y`). -/
theorem sun_endow_clear (y δ : ℝ) (s : Fin 3) : sunEndow y δ 0 s + sunEndow y δ 1 s = y := by
  fin_cases s <;> simp [sunEndow]

/-- LS, pp. 1144–1145: at the symmetric contingent-claim prices `q_s = 1/3` (the sunspot
probabilities; aggregate endowment is the same in every state) each household can afford the
pooled allocation `y/2` in every state: its endowment has the same value `y/2`. -/
theorem sun_pooling_budget (y δ : ℝ) (i : Fin 2) :
    ∑ s : Fin 3, (1 / 3 : ℝ) * sunEndow y δ i s = ∑ _s : Fin 3, (1 / 3 : ℝ) * (y / 2) := by
  fin_cases i <;> simp [sunEndow, Fin.sum_univ_three] <;> ring

/-- LS, pp. 1144–1145, perfect pooling: with a concave, increasing utility `u` on `[0, ∞)`, at
prices `q_s = 1/3` no affordable nonnegative state-contingent plan gives household `i` a higher
expected utility than consuming `y/2` in every state. Together with `sun_endow_clear` and
`sun_pooling_budget`, `q = 1/3` and `c = y/2` form an Arrow–Debreu equilibrium. -/
theorem sun_pooling_optimal {u : ℝ → ℝ} {y δ : ℝ} (hy : 0 ≤ y) (hu : ConcaveOn ℝ (Set.Ici 0) u)
    (humono : MonotoneOn u (Set.Ici 0)) (i : Fin 2) (c : Fin 3 → ℝ) (hc : ∀ s, 0 ≤ c s)
    (hbud : ∑ s : Fin 3, (1 / 3 : ℝ) * c s ≤ ∑ s : Fin 3, (1 / 3 : ℝ) * sunEndow y δ i s) :
    ∑ s : Fin 3, (1 / 3 : ℝ) * u (c s) ≤ ∑ _s : Fin 3, (1 / 3 : ℝ) * u (y / 2) := by
  rw [sun_pooling_budget] at hbud
  have hJ := hu.le_map_sum (t := Finset.univ) (w := fun _ => (1 / 3 : ℝ)) (p := c)
    (fun _ _ => by norm_num) (by simp) (fun s _ => hc s)
  simp only [smul_eq_mul] at hJ
  have hmean : ∑ s : Fin 3, (1 / 3 : ℝ) * c s ≤ y / 2 := by
    have : ∑ _s : Fin 3, (1 / 3 : ℝ) * (y / 2) = y / 2 := by
      simp
    linarith
  have h0 : 0 ≤ ∑ s : Fin 3, (1 / 3 : ℝ) * c s :=
    Finset.sum_nonneg fun s _ => mul_nonneg (by norm_num) (hc s)
  have hm := humono (Set.mem_Ici.2 h0) (Set.mem_Ici.2 (by linarith)) hmean
  have : ∑ _s : Fin 3, (1 / 3 : ℝ) * u (y / 2) = u (y / 2) := by
    simp
  linarith

/-- LS, pp. 1144–1145: ex ante, pooling is at least as good as keeping the after-sunspot
endowments (when they are nonnegative, `|δ| ≤ y/2`): households use security markets to pool
the sunspot risk. -/
theorem sun_pooling_dominates {u : ℝ → ℝ} {y δ : ℝ} (hy : 0 ≤ y) (hδ : |δ| ≤ y / 2)
    (hu : ConcaveOn ℝ (Set.Ici 0) u) (humono : MonotoneOn u (Set.Ici 0)) (i : Fin 2) :
    ∑ s : Fin 3, (1 / 3 : ℝ) * u (sunEndow y δ i s) ≤ ∑ _s : Fin 3, (1 / 3 : ℝ) * u (y / 2) := by
  have h1 := neg_abs_le δ
  have h2 := le_abs_self δ
  refine sun_pooling_optimal hy hu humono i (sunEndow y δ i) (fun s => ?_) le_rfl
  fin_cases i <;> fin_cases s <;> simp [sunEndow] <;> linarith

/-- LS, §27.4.2, p. 1145: the seigniorage targets `x₁ = x₂ = (1/2) f(1/(1 + ε))(1 − 1/(1 + ε))`
split world seigniorage at gross money growth `1 + ε`, (27.3.10)–(27.3.11), and are positive
when `ε > 0` and `f > 0`. -/
theorem sun_ftpl_targets {ε : ℝ} (f : ℝ → ℝ) (hε : 0 < ε) (hf : 0 < f (1 / (1 + ε))) :
    1 / 2 * f (1 / (1 + ε)) * (1 - 1 / (1 + ε)) + 1 / 2 * f (1 / (1 + ε)) * (1 - 1 / (1 + ε)) =
      f (1 / (1 + ε)) * (1 - 1 / (1 + ε)) ∧ 0 < 1 / 2 * f (1 / (1 + ε)) * (1 - 1 / (1 + ε)) := by
  refine ⟨by ring, ?_⟩
  have : 1 / (1 + ε) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have : 0 < 1 - 1 / (1 + ε) := by linarith
  positivity

/-- LS, §27.4.2, p. 1145: with `M_{10} = M_{20}` and equal nonzero seigniorage targets, (27.3.12)
pins the exchange rate at `e = 1` at every date (case ii). -/
theorem sun_ftpl_e_one {ε x M0 : ℝ} {M1 M2 p1 p2 : ℕ → ℝ} (hx : x ≠ 0) (hp1 : ∀ t, p1 t ≠ 0)
    (hp2 : ∀ t, p2 t ≠ 0) (hM2 : ∀ t, M2 t ≠ 0) (hM0 : M0 ≠ 0)
    (h1 : ∀ t, ε * M1 t / p1 t = x) (h2 : ∀ t, ε * M2 t / p2 t = x)
    (hM1g : ∀ t, M1 t = (1 + ε) ^ t * M0) (hM2g : ∀ t, M2 t = (1 + ε) ^ t * M0) (t : ℕ) :
    p1 t / p2 t = 1 := by
  rw [(eq_27_3_12 hx hx hp1 hp2 hM2 h1 h2 hM1g hM2g t).2]
  field_simp

/-- LS, §27.4.2, pp. 1145–1146: a government whose currency is worthless (real balances
`M_{it}/p_{it} = 0`, "`p_{it} = ∞`") raises no real seigniorage, so it cannot meet a positive
target `x_i`: under the fiscal theory cases i) and iii) are not equilibria. -/
theorem sun_ftpl_worthless {ε x m : ℝ} (hx : 0 < x) (hm : m = 0) : ε * m ≠ x := by
  rw [hm, mul_zero]; exact hx.ne

end LS.FiscalMonetaryInflation
