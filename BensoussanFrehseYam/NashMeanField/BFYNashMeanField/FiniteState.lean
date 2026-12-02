/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYNashMeanField.NashPoint
import BFYFiniteStateMFG.HJB

/-!
# The system of `N` HJB–FP pairs in finite state (9.5)–(9.6), (9.17)–(9.24)

Bensoussan, Frehse and Yam (2013), Sections 9.2, 9.4 and 9.5, pp. 90–94, at level (a) in the
finite-state continuous-time setting of the tool project `FiniteStateMFG`.

**Model** (`nmf_Model`). `N` players; player `i`'s representative state jumps from `x` to `y` at
rate `Qⁱ(x, m, v)(y)`, where `v = (v¹, …, vᴺ)` are the controls of all players applied at `x` (the
book's `gⁱ(x, v(x))`: "each player sees the feedbacks of his or her opponents acting on his or her
own trajectory") and `m = (m¹, …, mᴺ)` the vector of laws; running cost `fⁱ(x, m, v)`, terminal
cost `hⁱ(x, m)`. This is the general form (9.23)–(9.24) of Section 9.5; the form (9.1)–(9.6) of
Section 9.2, with `Qⁱ(x, v)`, `fⁱ(x, v) + f₀ⁱ(x, mⁱ)` and `hⁱ(x, mⁱ)`, is `nmf_basic`
(`nmf_basic_lag`: the right side of (9.5) is `Hⁱ(x, Du) + f₀ⁱ(x, mⁱ)`).

* the Lagrangian (9.1) `Lⁱ(x, m, v, qⁱ) = fⁱ + Σ_y Qⁱ(y) qⁱ_y` (`nmf_lag`); a Nash point of the
  Lagrangians (9.2) at `q = (u¹(t), …, uᴺ(t))` (`NashPoint.nmf_IsNashPt`); the generator, the
  law (9.6)/(9.21) and the cost (9.18) of a feedback profile against flows `m(t)` (`nmf_gen`,
  `nmf_IsLaw`, `nmf_cost`); Nash equilibria of the game (9.17)–(9.18) for fixed flows
  (`nmf_IsNash`), and mean field Nash equilibria (`nmf_IsMFNash`);
* the HJB system (9.5)/(9.19) with Nash-point feedback (`nmf_IsHJB`) and the full system
  (9.5)–(9.6) (`nmf_IsSystem`);
* **verification** (9.19)–(9.22): a solution of the HJB system gives a Nash equilibrium of the
  game for the given flows (`eq_9_19`) with value `⟨m₀ⁱ, uⁱ(0)⟩` (`eq_9_22`); with the
  Fokker–Planck equations, a solution of the system is a mean field Nash equilibrium (`eq_9_5`).
  The proof applies `FiniteStateMFG.fsm_verification` to player `i`'s problem with the others'
  feedbacks frozen (`nmf_devModel`, time carried by the flow `nmf_clock`);
* the law exists and is a probability vector (`nmf_law_exists`);
* **the first-order system (9.2) is not enough** (`nmf_foc_not_nash`): with `f(v) = −v²` the
  stationary control satisfies (9.2), the HJB and FP equations hold, yet it is not a Nash
  equilibrium;
* **existence** (beyond the text): with uncontrolled jump rates and a static Nash point of the
  running costs at each state, the system (9.5)–(9.6) has a solution
  (`nmf_system_exists_uncontrolled`); in a two-state, two-player instance with actions in
  `[−1, 1]` the static Nash point comes from Kakutani's theorem (`nmf_exModel`,
  `nmf_exModel_system_exists`, `nmf_exModel_mfNash_exists`).

Departures: finite state instead of diffusions on `ℝⁿ` (`A`, `A*` and `div(Gⁱm)` become the
generator and its transpose); Nash points are genuine minimisers, not solutions of (9.2); Nash
equilibria are among feedbacks whose deviation laws exist with integrable running cost.
-/

namespace BFY.NashMeanField

open Set Filter Topology Matrix MeasureTheory

/-- BFY, (9.1), (9.23)–(9.24), pp. 90, 94 [level (a)]: finite-state data of the `N`-player
game: jump rates `Q i x m v y` of player `i`'s state (controls `v` of all players applied at `x`,
laws `m` of all players), running cost `f i x m v`, terminal cost `h i x m`. -/
structure nmf_Model (N : ℕ) (X V : Type*) [Fintype X] where
  /-- The controlled jump rates of player `i`. -/
  Q : Fin N → X → (Fin N → X → ℝ) → (Fin N → V) → X → ℝ
  /-- The running cost of player `i`. -/
  f : Fin N → X → (Fin N → X → ℝ) → (Fin N → V) → ℝ
  /-- The terminal cost of player `i`. -/
  h : Fin N → X → (Fin N → X → ℝ) → ℝ
  /-- Jump rates are nonnegative. -/
  rate_nonneg : ∀ i x m v y, x ≠ y → 0 ≤ Q i x m v y
  /-- Rows sum to zero. -/
  rate_sum : ∀ i x m v, ∑ y, Q i x m v y = 0

variable {N : ℕ} {X V : Type*} [Fintype X]

/-- The vector of controls `(v¹(t, x), …, vᴺ(t, x))` of a feedback profile at `(t, x)`. -/
def nmf_ctrl (v : Fin N → ℝ → X → V) (t : ℝ) (x : X) : Fin N → V := fun k => v k t x

/-- BFY, (9.1), p. 90 [level (a)]: the Lagrangian `Lⁱ(x, m, v, qⁱ) = fⁱ + Σ_y Qⁱ(x, m, v)(y) qⁱ_y`
(finite-state form of `fⁱ + qⁱ·gⁱ`). -/
def nmf_lag (M : nmf_Model N X V) (i : Fin N) (x : X) (m : Fin N → X → ℝ) (w : Fin N → V)
    (q : X → ℝ) : ℝ :=
  M.f i x m w + ∑ y, M.Q i x m w y * q y

/-- The generator of player `i`'s state under the feedback profile `v` against the flows `m`. -/
def nmf_gen (M : nmf_Model N X V) (m : ℝ → Fin N → X → ℝ) (i : Fin N) (v : Fin N → ℝ → X → V)
    (t : ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y => M.Q i x (m t) (nmf_ctrl v t x) y

/-- The running cost `Σ_x p_x fⁱ(x, m(t), v(t, x))` of player `i`. -/
def nmf_runCost (M : nmf_Model N X V) (m : ℝ → Fin N → X → ℝ) (i : Fin N)
    (v : Fin N → ℝ → X → V) (p : ℝ → X → ℝ) (t : ℝ) : ℝ :=
  ∑ x, p t x * M.f i x (m t) (nmf_ctrl v t x)

/-- BFY, (9.18), p. 93 [level (a)]: player `i`'s cost of the profile `v` with state law `p`
against the flows `m`: `∫₀ᵀ Σ_x p_x fⁱ dt + Σ_x p_x(T) hⁱ(x, m(T))`. -/
noncomputable def nmf_cost (M : nmf_Model N X V) (T : ℝ) (m : ℝ → Fin N → X → ℝ) (i : Fin N)
    (v : Fin N → ℝ → X → V) (p : ℝ → X → ℝ) : ℝ :=
  (∫ t in (0)..T, nmf_runCost M m i v p t) + ∑ x, p T x * M.h i x (m T)

/-- BFY, (9.6), (9.9), (9.21), pp. 90–94 [level (a)]: `p` is the law of player `i`'s state under
the profile `v` against the flows `m`, from `m₀`: `ṗ = p A(t)`, `p(0) = m₀`, `p ≥ 0`. -/
def nmf_IsLaw (M : nmf_Model N X V) (T : ℝ) (m₀ : X → ℝ) (m : ℝ → Fin N → X → ℝ) (i : Fin N)
    (v : Fin N → ℝ → X → V) (p : ℝ → X → ℝ) : Prop :=
  p 0 = m₀ ∧ BFY.FiniteStateMFG.fsm_IsSol (BFY.FiniteStateMFG.fsm_fpField (nmf_gen M m i v)) T p ∧
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ p t x

/-- BFY, (9.17)–(9.18), p. 93 [level (a)]: `v̂` is a **Nash equilibrium of the game for the
flows `m`**: no player `i` lowers the cost (9.18) by a unilateral deviation `w` (among feedbacks
with a law and integrable running cost). -/
def nmf_IsNash (M : nmf_Model N X V) (T : ℝ) (m₀ : Fin N → X → ℝ) (m : ℝ → Fin N → X → ℝ)
    (vh : Fin N → ℝ → X → V) : Prop :=
  ∀ i (w : ℝ → X → V) (ph p : ℝ → X → ℝ), nmf_IsLaw M T (m₀ i) m i vh ph →
    nmf_IsLaw M T (m₀ i) m i (Function.update vh i w) p →
    IntervalIntegrable (nmf_runCost M m i vh ph) volume 0 T →
    IntervalIntegrable (nmf_runCost M m i (Function.update vh i w) p) volume 0 T →
    nmf_cost M T m i vh ph ≤ nmf_cost M T m i (Function.update vh i w) p

/-- BFY, (9.19)–(9.21), pp. 93–94 [level (a)]: a **mean field Nash equilibrium**: `v̂` is a Nash
equilibrium of the game for the flows `m`, and each `mⁱ` is the law of player `i` under `v̂`. -/
def nmf_IsMFNash (M : nmf_Model N X V) (T : ℝ) (m₀ : Fin N → X → ℝ) (vh : Fin N → ℝ → X → V)
    (m : ℝ → Fin N → X → ℝ) : Prop :=
  (∀ i, nmf_IsLaw M T (m₀ i) m i vh (fun t => m t i)) ∧ nmf_IsNash M T m₀ m vh

/-- BFY, (9.5), (9.19), (9.23), pp. 90–94 [level (a)]: the **HJB system** for the flows `m`:
at every `(t, x)` the controls `v̂(t, x)` are a Nash point of the Lagrangians at
`q = (u¹(t), …, uᴺ(t))`, and `−u̇ⁱ = Lⁱ(x, m(t), v̂(t, x), uⁱ(t))` (`= Hⁱ(x, m, Du)`),
`uⁱ(T) = hⁱ(·, m(T))`. -/
def nmf_IsHJB (M : nmf_Model N X V) (T : ℝ) (m : ℝ → Fin N → X → ℝ) (u : Fin N → ℝ → X → ℝ)
    (vh : Fin N → ℝ → X → V) : Prop :=
  (∀ t ∈ Icc 0 T, ∀ x, nmf_IsNashPt (fun i w => nmf_lag M i x (m t) w (u i t)) Set.univ
      (nmf_ctrl vh t x)) ∧
    (∀ i, ∀ t ∈ Icc 0 T, HasDerivWithinAt (u i)
      (fun x => -nmf_lag M i x (m t) (nmf_ctrl vh t x) (u i t)) (Icc 0 T) t) ∧
    ∀ i x, u i T x = M.h i x (m T)

/-- BFY, (9.5)–(9.6), (9.23)–(9.24), pp. 90, 94 [level (a)]: the **system of `N` HJB–FP pairs**:
the HJB system for the flows `m`, and each `mⁱ` the law of player `i` under `v̂` from `m₀ⁱ`. -/
def nmf_IsSystem (M : nmf_Model N X V) (T : ℝ) (m₀ : Fin N → X → ℝ) (u : Fin N → ℝ → X → ℝ)
    (m : ℝ → Fin N → X → ℝ) (vh : Fin N → ℝ → X → V) : Prop :=
  nmf_IsHJB M T m u vh ∧ ∀ i, nmf_IsLaw M T (m₀ i) m i vh (fun t => m t i)

/-- The flow `t ↦ (t, …, t)`, which carries time into the `m` argument of a
`FiniteStateMFG.fsm_Model`. -/
def nmf_clock : ℝ → X → ℝ := fun t _ => t

/-- Player `i`'s control problem with the other players' feedbacks `v̂` and the flows `m` frozen,
as a `FiniteStateMFG.fsm_Model` whose population argument carries time (`nmf_clock`). -/
def nmf_devModel (M : nmf_Model N X V) (m : ℝ → Fin N → X → ℝ) (vh : Fin N → ℝ → X → V)
    (i : Fin N) : BFY.FiniteStateMFG.fsm_Model X V where
  Q x μ a y := M.Q i x (m (μ x)) (Function.update (nmf_ctrl vh (μ x) x) i a) y
  f x μ a := M.f i x (m (μ x)) (Function.update (nmf_ctrl vh (μ x) x) i a)
  h x μ := M.h i x (m (μ x))
  rate_nonneg x _ _ y hxy := M.rate_nonneg i x _ _ y hxy
  rate_sum x _ _ := M.rate_sum i x _ _

omit [Fintype X] in
/-- The controls of a unilateral deviation:
`(v̂ with vⁱ = w)(t, x) = v̂(t, x) with vⁱ = w(t, x)`. -/
theorem nmf_ctrl_update [DecidableEq (Fin N)] (vh : Fin N → ℝ → X → V) (i : Fin N)
    (w : ℝ → X → V) (t : ℝ) (x : X) :
    nmf_ctrl (Function.update vh i w) t x = Function.update (nmf_ctrl vh t x) i (w t x) := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp [nmf_ctrl]
  · simp [nmf_ctrl, Function.update_of_ne hk]

/-- The generator of the deviation model is that of the deviation profile. -/
theorem nmf_devModel_gen (M : nmf_Model N X V) (m : ℝ → Fin N → X → ℝ)
    (vh : Fin N → ℝ → X → V) (i : Fin N) (w : ℝ → X → V) :
    BFY.FiniteStateMFG.fsm_genPath (nmf_devModel M m vh i) nmf_clock w =
      nmf_gen M m i (Function.update vh i w) := by
  classical
  funext t
  ext x y
  simp [BFY.FiniteStateMFG.fsm_genPath, BFY.FiniteStateMFG.fsm_gen, nmf_gen, nmf_devModel,
    nmf_clock, nmf_ctrl_update]

/-- The running cost of the deviation model is that of the deviation profile. -/
theorem nmf_devModel_runCost (M : nmf_Model N X V) (m : ℝ → Fin N → X → ℝ)
    (vh : Fin N → ℝ → X → V) (i : Fin N) (w : ℝ → X → V) (p : ℝ → X → ℝ) :
    BFY.FiniteStateMFG.fsm_runCost (nmf_devModel M m vh i) nmf_clock w p =
      nmf_runCost M m i (Function.update vh i w) p := by
  classical
  funext t
  simp [BFY.FiniteStateMFG.fsm_runCost, nmf_runCost, nmf_devModel, nmf_clock, nmf_ctrl_update]

/-- The cost of the deviation model is the cost (9.18) of the deviation profile. -/
theorem nmf_devModel_cost (M : nmf_Model N X V) (T : ℝ) (m : ℝ → Fin N → X → ℝ)
    (vh : Fin N → ℝ → X → V) (i : Fin N) (w : ℝ → X → V) (p : ℝ → X → ℝ) :
    BFY.FiniteStateMFG.fsm_cost (nmf_devModel M m vh i) T nmf_clock w p =
      nmf_cost M T m i (Function.update vh i w) p := by
  rw [BFY.FiniteStateMFG.fsm_cost, nmf_devModel_runCost, nmf_cost]
  rfl

/-- The Lagrangian of the deviation model is player `i`'s Lagrangian at the deviation. -/
theorem nmf_devModel_lag (M : nmf_Model N X V) (m : ℝ → Fin N → X → ℝ)
    (vh : Fin N → ℝ → X → V) (i : Fin N) (x : X) (t : ℝ) (a : V) (q : X → ℝ) :
    BFY.FiniteStateMFG.fsm_lag (nmf_devModel M m vh i) x (nmf_clock t) a q =
      nmf_lag M i x (m t) (Function.update (nmf_ctrl vh t x) i a) q := rfl

/-- BFY, (9.19), pp. 93–94 [level (a)]: **verification: the HJB system gives a Nash
equilibrium** of the game (9.17)–(9.18) for the flows `m`. -/
theorem eq_9_19 (M : nmf_Model N X V) {T : ℝ} (hT : 0 ≤ T) (m₀ : Fin N → X → ℝ)
    {m : ℝ → Fin N → X → ℝ} {u : Fin N → ℝ → X → ℝ} {vh : Fin N → ℝ → X → V}
    (hhjb : nmf_IsHJB M T m u vh) : nmf_IsNash M T m₀ m vh := by
  classical
  intro i w ph p hph hp hiph hip
  have hself : ∀ t x, Function.update (nmf_ctrl vh t x) i (vh i t x) = nmf_ctrl vh t x :=
    fun t x => Function.update_eq_self i _
  have hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt (u i) (fun x => -BFY.FiniteStateMFG.fsm_lag
      (nmf_devModel M m vh i) x (nmf_clock t) (vh i t x) (u i t)) (Icc 0 T) t := by
    intro t ht
    simp only [nmf_devModel_lag, hself]
    exact hhjb.2.1 i t ht
  have hmin : ∀ t ∈ Icc 0 T, ∀ x a,
      BFY.FiniteStateMFG.fsm_lag (nmf_devModel M m vh i) x (nmf_clock t) (vh i t x) (u i t) ≤
        BFY.FiniteStateMFG.fsm_lag (nmf_devModel M m vh i) x (nmf_clock t) a (u i t) := by
    intro t ht x a
    simp only [nmf_devModel_lag, hself]
    exact (hhjb.1 t ht x).2 i a (Set.mem_univ _)
  have huT : ∀ x, u i T x = (nmf_devModel M m vh i).h x (nmf_clock T) := hhjb.2.2 i
  have hvh : Function.update vh i (vh i) = vh := Function.update_eq_self i vh
  have hpw : BFY.FiniteStateMFG.fsm_IsSol (BFY.FiniteStateMFG.fsm_fpField
      (BFY.FiniteStateMFG.fsm_genPath (nmf_devModel M m vh i) nmf_clock w)) T p := by
    rw [nmf_devModel_gen]
    exact hp.2.1
  have hph' : BFY.FiniteStateMFG.fsm_IsSol (BFY.FiniteStateMFG.fsm_fpField
      (BFY.FiniteStateMFG.fsm_genPath (nmf_devModel M m vh i) nmf_clock (vh i))) T ph := by
    rw [nmf_devModel_gen, hvh]
    exact hph.2.1
  have hle := BFY.FiniteStateMFG.fsm_verification (nmf_devModel M m vh i) hT hu hmin huT hpw
    hp.2.2 (by rw [nmf_devModel_runCost]; exact hip)
  have heq := BFY.FiniteStateMFG.fsm_verification_eq (nmf_devModel M m vh i) hT hu huT hph'
    (by rw [nmf_devModel_runCost, hvh]; exact hiph)
  rw [nmf_devModel_cost] at hle heq
  rw [hvh] at heq
  rw [heq, hph.1, ← hp.1]
  exact hle

/-- BFY, (9.22), p. 94 [level (a)]: **the equilibrium value**: if `u` solves the HJB system and
`p̂` is the law of player `i` under `v̂` from `m₀ⁱ` with integrable running cost, then
`Jⁱ(v̂, m) = ⟨m₀ⁱ, uⁱ(0)⟩`. -/
theorem eq_9_22 (M : nmf_Model N X V) {T : ℝ} (hT : 0 ≤ T) {m₀ : X → ℝ}
    {m : ℝ → Fin N → X → ℝ} {u : Fin N → ℝ → X → ℝ} {vh : Fin N → ℝ → X → V}
    (hhjb : nmf_IsHJB M T m u vh) (i : Fin N) {ph : ℝ → X → ℝ}
    (hph : nmf_IsLaw M T m₀ m i vh ph)
    (hint : IntervalIntegrable (nmf_runCost M m i vh ph) volume 0 T) :
    nmf_cost M T m i vh ph = m₀ ⬝ᵥ u i 0 := by
  classical
  have hself : ∀ t x, Function.update (nmf_ctrl vh t x) i (vh i t x) = nmf_ctrl vh t x :=
    fun t x => Function.update_eq_self i _
  have hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt (u i) (fun x => -BFY.FiniteStateMFG.fsm_lag
      (nmf_devModel M m vh i) x (nmf_clock t) (vh i t x) (u i t)) (Icc 0 T) t := by
    intro t ht
    simp only [nmf_devModel_lag, hself]
    exact hhjb.2.1 i t ht
  have hvh : Function.update vh i (vh i) = vh := Function.update_eq_self i vh
  have hph' : BFY.FiniteStateMFG.fsm_IsSol (BFY.FiniteStateMFG.fsm_fpField
      (BFY.FiniteStateMFG.fsm_genPath (nmf_devModel M m vh i) nmf_clock (vh i))) T ph := by
    rw [nmf_devModel_gen, hvh]
    exact hph.2.1
  have heq := BFY.FiniteStateMFG.fsm_verification_eq (nmf_devModel M m vh i) hT hu (hhjb.2.2 i)
    hph' (by rw [nmf_devModel_runCost, hvh]; exact hint)
  rw [nmf_devModel_cost, hvh] at heq
  rw [heq, hph.1]

/-- BFY, (9.5)–(9.6) and (9.19)–(9.22), pp. 90–94 [level (a)]: **a solution of the system of
HJB–FP pairs is a mean field Nash equilibrium**: `v̂` is a Nash equilibrium of the game for the
flows `m`, and each `mⁱ` is the law of player `i` under `v̂`. -/
theorem eq_9_5 (M : nmf_Model N X V) {T : ℝ} (hT : 0 ≤ T) {m₀ : Fin N → X → ℝ}
    {u : Fin N → ℝ → X → ℝ} {m : ℝ → Fin N → X → ℝ} {vh : Fin N → ℝ → X → V}
    (hs : nmf_IsSystem M T m₀ u m vh) : nmf_IsMFNash M T m₀ vh m :=
  ⟨hs.2, eq_9_19 M hT m₀ hs.1⟩

/-- BFY, (9.6), (9.21), pp. 90, 94 [level (a)]: **the Fokker–Planck equation is well posed in
finite state**: for a profile whose jump rates are continuous in time, player `i`'s law from a
probability vector `m₀` exists and stays a probability vector. -/
theorem nmf_law_exists (M : nmf_Model N X V) {T : ℝ} (hT : 0 ≤ T) {m₀ : X → ℝ}
    (hm₀ : SargentStachurski.ContinuousTime.IsDistribution m₀) (m : ℝ → Fin N → X → ℝ)
    (i : Fin N) (v : Fin N → ℝ → X → V)
    (hc : ∀ x y, ContinuousOn (fun t => M.Q i x (m t) (nmf_ctrl v t x) y) (Icc 0 T)) :
    ∃ p, nmf_IsLaw M T m₀ m i v p ∧
      ∀ t ∈ Icc 0 T, SargentStachurski.ContinuousTime.IsDistribution (p t) := by
  classical
  have hself : ∀ t x, Function.update (nmf_ctrl v t x) i (v i t x) = nmf_ctrl v t x :=
    fun t x => Function.update_eq_self i _
  have hv : Function.update v i (v i) = v := Function.update_eq_self i v
  obtain ⟨p, hp, hd⟩ := BFY.FiniteStateMFG.fsm_law_exists (nmf_devModel M m v i) hT hm₀
    (mbar := nmf_clock) (v := v i) (fun x y => by
      simp only [nmf_devModel, nmf_clock, hself]
      exact hc x y)
  refine ⟨p, ⟨hp.1, ?_, hp.2.2⟩, hd⟩
  have h := hp.2.1
  rw [nmf_devModel_gen, hv] at h
  exact h

/-- BFY, (9.1)–(9.6), pp. 90 [level (a)]: the **model of Section 9.2** as an `nmf_Model`:
jump rates `Qⁱ(x, v)` (the drift `gⁱ(x, v)`), running cost `fⁱ(x, v) + f₀ⁱ(x, mⁱ)`, terminal
cost `hⁱ(x, mⁱ)`. -/
def nmf_basic (Q : Fin N → X → (Fin N → V) → X → ℝ) (f : Fin N → X → (Fin N → V) → ℝ)
    (f₀ h : Fin N → X → (X → ℝ) → ℝ) (hQ0 : ∀ i x v y, x ≠ y → 0 ≤ Q i x v y)
    (hQs : ∀ i x v, ∑ y, Q i x v y = 0) : nmf_Model N X V where
  Q i x _ v y := Q i x v y
  f i x m v := f i x v + f₀ i x (m i)
  h i x m := h i x (m i)
  rate_nonneg i x _ v y hxy := hQ0 i x v y hxy
  rate_sum i x _ v := hQs i x v

/-- BFY, (9.3) and (9.5), p. 90 [level (a)]: in the model of Section 9.2 the Lagrangian is
`Lⁱ(x, v, qⁱ) + f₀ⁱ(x, mⁱ)`, so the HJB equation of `nmf_IsHJB` is (9.5):
`−u̇ⁱ = Hⁱ(x, Du) + f₀ⁱ(x, mⁱ(t))`, and its Nash points are those of the `Lⁱ` alone. -/
theorem nmf_basic_lag (Q : Fin N → X → (Fin N → V) → X → ℝ) (f : Fin N → X → (Fin N → V) → ℝ)
    (f₀ h : Fin N → X → (X → ℝ) → ℝ) (hQ0 : ∀ i x v y, x ≠ y → 0 ≤ Q i x v y)
    (hQs : ∀ i x v, ∑ y, Q i x v y = 0) (i : Fin N) (x : X) (m : Fin N → X → ℝ)
    (w : Fin N → V) (q : X → ℝ) :
    nmf_lag (nmf_basic Q f f₀ h hQ0 hQs) i x m w q =
      (f i x w + ∑ y, Q i x w y * q y) + f₀ i x (m i) := by
  simp only [nmf_lag, nmf_basic]
  ring

/-- The running cost `f(v) = −v²` of the counterexample `nmf_ceModel`. -/
def nmf_ceF : Fin 1 → Unit → (Fin 1 → ℝ) → ℝ := fun _ _ v => -(v 0) ^ 2

/-- BFY, (9.2), (9.17)–(9.20), pp. 90–94 [level (a)]: **the first-order system (9.2) does not
give a Nash equilibrium.** One player, one state, actions in `ℝ`, no jumps, running cost
`f(v) = −v²`, no `f₀`, no terminal cost (`nmf_ceModel`). The control `v̂ = 0` solves (9.2),
`u = 0` solves the backward equation (9.5) with it, `m = 1` is the law (9.6); but for `T > 0`
the deviation `w = 1` lowers the cost from `0` to `−T`, so `v̂` is not a Nash equilibrium. -/
def nmf_ceModel : nmf_Model 1 Unit ℝ :=
  nmf_basic (fun _ _ _ _ => 0) nmf_ceF (fun _ _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ _ _ _ => le_rfl) (fun _ _ _ => by simp)

/-- BFY, (9.2) and p. 92 [level (a)]: **first-order conditions without a Nash equilibrium** in
`nmf_ceModel` (see there). -/
theorem nmf_foc_not_nash {T : ℝ} (hT : 0 < T) :
    (∀ t x, HasDerivAt (fun a => nmf_lag nmf_ceModel 0 x (fun _ _ => 1)
        (Function.update (nmf_ctrl (fun _ _ _ => (0 : ℝ)) t x) 0 a) 0) 0 0) ∧
    (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun _ (_ : Unit) => (0 : ℝ))
      (fun x => -nmf_lag nmf_ceModel 0 x (fun _ _ => 1)
        (nmf_ctrl (fun _ _ _ => (0 : ℝ)) t x) 0) (Icc 0 T) t) ∧
    nmf_IsLaw nmf_ceModel T (fun _ => 1) (fun _ _ _ => 1) 0 (fun _ _ _ => 0) (fun _ _ => 1) ∧
    ¬ nmf_IsNash nmf_ceModel T (fun _ _ => 1) (fun _ _ _ => 1) (fun _ _ _ => 0) := by
  have hlag : ∀ x m (w : Fin 1 → ℝ) (q : Unit → ℝ), nmf_lag nmf_ceModel 0 x m w q = -(w 0) ^ 2 := by
    intro x m w q
    simp [nmf_lag, nmf_ceModel, nmf_basic, nmf_ceF]
  have hlaw : ∀ v : Fin 1 → ℝ → Unit → ℝ,
      nmf_IsLaw nmf_ceModel T (fun _ => 1) (fun _ _ _ => 1) 0 v (fun _ _ => 1) := by
    intro v
    refine ⟨rfl, fun t _ => ?_, fun _ _ _ => zero_le_one⟩
    have h0 : BFY.FiniteStateMFG.fsm_fpField (nmf_gen nmf_ceModel (fun _ _ _ => 1) 0 v) t
        (fun _ => 1) = 0 := by
      funext x
      simp [BFY.FiniteStateMFG.fsm_fpField, nmf_gen, nmf_ceModel, nmf_basic, vecMul,
        dotProduct]
    rw [h0]
    exact hasDerivWithinAt_const _ _ _
  refine ⟨fun t x => ?_, fun t _ => ?_, hlaw _, fun hN => ?_⟩
  · simp only [hlag, Function.update_self]
    convert (hasDerivAt_pow 2 (0 : ℝ)).neg using 1
    simp
  · have h : (fun x => -nmf_lag nmf_ceModel 0 x (fun _ _ => 1)
        (nmf_ctrl (fun _ _ _ => (0 : ℝ)) t x) 0) = fun _ => 0 := by
      funext x
      simp [hlag, nmf_ctrl]
    rw [h]
    exact hasDerivWithinAt_const _ _ _
  · have hrun : ∀ v : Fin 1 → ℝ → Unit → ℝ, nmf_runCost nmf_ceModel (fun _ _ _ => 1) 0 v
        (fun _ _ => 1) = fun t => -(v 0 t ()) ^ 2 := by
      intro v
      funext t
      simp [nmf_runCost, nmf_ceModel, nmf_basic, nmf_ctrl, nmf_ceF]
    have h := hN 0 (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (hlaw _) (hlaw _)
      (by rw [hrun]; exact intervalIntegrable_const)
      (by rw [hrun]; simp only [Function.update_self]; exact intervalIntegrable_const)
    simp only [nmf_cost, hrun, Function.update_self] at h
    simp [nmf_ceModel, nmf_basic] at h
    linarith

/-- BFY, (9.5)–(9.6), pp. 90 [level (a)], beyond the text: **existence with uncontrolled
dynamics.** In the model of Section 9.2, if the jump rates do not depend on the controls
(`Qⁱ(x, v)(y) = Rⁱ(x, y)`), the running costs `fⁱ(x, ·)` have a Nash point at every state, and
`f₀ⁱ(x, ·)` is continuous, then for probability vectors `m₀ⁱ` the system (9.5)–(9.6) has a
solution. (The Nash point of the Lagrangians then does not depend on `q`.) -/
theorem nmf_system_exists_uncontrolled (Q : Fin N → X → (Fin N → V) → X → ℝ)
    (f : Fin N → X → (Fin N → V) → ℝ) (f₀ h : Fin N → X → (X → ℝ) → ℝ)
    (hQ0 : ∀ i x v y, x ≠ y → 0 ≤ Q i x v y) (hQs : ∀ i x v, ∑ y, Q i x v y = 0)
    (R : Fin N → X → X → ℝ) (hQR : ∀ i x v y, Q i x v y = R i x y)
    (hnash : ∀ x, ∃ w, nmf_IsNashPt (fun i w => f i x w) Set.univ w)
    (hf₀ : ∀ i x, Continuous (f₀ i x)) {T : ℝ} (hT : 0 ≤ T) {m₀ : Fin N → X → ℝ}
    (hm₀ : ∀ i, SargentStachurski.ContinuousTime.IsDistribution (m₀ i)) :
    ∃ u m vh, nmf_IsSystem (nmf_basic Q f f₀ h hQ0 hQs) T m₀ u m vh ∧
      ∀ i t x, vh i t x = vh i 0 x := by
  choose ws hws using hnash
  set A : Fin N → ℝ → Matrix X X ℝ := fun i _ => Matrix.of (R i) with hA
  have hAc : ∀ i x y, ContinuousOn (fun t => A i t x y) (Icc 0 T) := fun _ _ _ =>
    continuousOn_const
  have hAint : ∀ i, ∀ t ∈ Icc 0 T, SargentStachurski.ContinuousTime.IsIntensity (A i t) := by
    intro i t _
    refine ⟨fun x y hxy => ?_, fun x => ?_⟩
    · simp only [hA, Matrix.of_apply, ← hQR i x (ws x) y]
      exact hQ0 i x _ y hxy
    · simp only [hA, Matrix.of_apply, ← hQR i x (ws x)]
      exact hQs i x _
  have hm : ∀ i, ∃ p : ℝ → X → ℝ, p 0 = m₀ i ∧
      BFY.FiniteStateMFG.fsm_IsSol (BFY.FiniteStateMFG.fsm_fpField (A i)) T p :=
    fun i => BFY.FiniteStateMFG.fsm_fp_exists hT (hAc i) (m₀ i)
  choose p hp0 hpsol using hm
  have hpd : ∀ i, ∀ t ∈ Icc 0 T, SargentStachurski.ContinuousTime.IsDistribution (p i t) :=
    fun i => BFY.FiniteStateMFG.fsm_fp_isDistribution hT (hAint i) (hAc i) (hpsol i)
      (by rw [hp0]; exact hm₀ i)
  have hc : ∀ i x, ContinuousOn (fun t => f i x (ws x) + f₀ i x (p i t)) (Icc 0 T) :=
    fun i x => continuousOn_const.add ((hf₀ i x).comp_continuousOn (hpsol i).continuousOn)
  have hu : ∀ i, ∃ u : ℝ → X → ℝ, u T = (fun x => h i x (p i T)) ∧
      BFY.FiniteStateMFG.fsm_IsSol (BFY.FiniteStateMFG.fsm_bwField (A i)
        (fun t x => f i x (ws x) + f₀ i x (p i t))) T u :=
    fun i => BFY.FiniteStateMFG.fsm_bw_exists hT (hAc i) (hc i) _
  choose u huT husol using hu
  set vh : Fin N → ℝ → X → V := fun i _ x => ws x i with hvh
  have hctrl : ∀ t x, nmf_ctrl vh t x = ws x := fun _ _ => rfl
  have hgen : ∀ i, nmf_gen (nmf_basic Q f f₀ h hQ0 hQs) (fun t k => p k t) i vh = A i := by
    intro i
    funext t
    ext x y
    simp [nmf_gen, nmf_basic, hA, hQR]
  refine ⟨u, fun t k => p k t, vh, ⟨⟨fun t _ x => ⟨fun _ => Set.mem_univ _, fun i a _ => ?_⟩,
    fun i t ht => ?_, fun i x => ?_⟩, fun i => ⟨hp0 i, ?_, fun t ht x => (hpd i t ht).nonneg x⟩⟩,
    fun _ _ _ => rfl⟩
  · simp only [nmf_basic_lag, hctrl, hQR]
    have := (hws x).2 i a (Set.mem_univ _)
    linarith
  · have h := husol i t ht
    convert h using 1
    funext x
    simp only [nmf_basic_lag, hctrl, BFY.FiniteStateMFG.fsm_bwField, hA, hQR, Pi.neg_apply,
      Pi.add_apply, mulVec, dotProduct, Matrix.of_apply]
    ring
  · rw [huT i]
    rfl
  · rw [hgen]
    exact hpsol i

/-- Lifting a Nash point in `Cᴺ` of payoffs on `Eᴺ` to the action type `C` (a subtype). -/
theorem nmf_isNashPt_subtype {E : Type*} {F : Fin N → (Fin N → E) → ℝ} {C : Set E}
    {v : Fin N → E} (hv : nmf_IsNashPt F C v) :
    nmf_IsNashPt (fun i (w : Fin N → C) => F i fun k => (w k : E)) Set.univ
      (fun k => ⟨v k, hv.1 k⟩) := by
  classical
  refine ⟨fun _ => Set.mem_univ _, fun i a _ => ?_⟩
  have h : (fun k => ((Function.update (fun k => (⟨v k, hv.1 k⟩ : C)) i a k : C) : E)) =
      Function.update v i (a : E) := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp
    · simp [Function.update_of_ne hk]
  simp only [h]
  exact hv.2 i a a.2

/-- The jump rates of the example `nmf_exModel`: switching at rate one. -/
def nmf_exQ : Fin 2 → Fin 2 → (Fin 2 → Icc (-1 : ℝ) 1) → Fin 2 → ℝ :=
  fun _ x _ y => if x = y then -1 else 1

/-- The running cost of the example `nmf_exModel`. -/
noncomputable def nmf_exF : Fin 2 → Fin 2 → (Fin 2 → Icc (-1 : ℝ) 1) → ℝ :=
  fun i x w => nmf_lqLag (1 / 2) 1 (fun _ => ((x : ℕ) : ℝ)) i fun k => (w k : ℝ)

/-- The example: two players, two states switching at rate one regardless of the controls,
actions in `[−1, 1]`, running cost the linear–quadratic Lagrangian `nmf_lqLag (1/2) 1` with
`qⁱ = x` (state-dependent), a congestion cost `f₀ⁱ(x, mⁱ) = mⁱ_x`, no terminal cost. -/
noncomputable def nmf_exModel : nmf_Model 2 (Fin 2) (Icc (-1 : ℝ) 1) :=
  nmf_basic nmf_exQ nmf_exF (fun _ x μ => μ x) (fun _ _ _ => 0)
    (fun _ x _ y hxy => by simp [nmf_exQ, hxy])
    (fun _ x _ => by fin_cases x <;> simp [nmf_exQ, Fin.sum_univ_two])

/-- BFY, (9.5)–(9.6), p. 90 [level (a)]: **non-vacuity: the system has a solution in the
example**, for every horizon and initial probability vectors; the static Nash point of the
running costs comes from Kakutani's theorem (`nmf_lq_nashPt_exists_box`). -/
theorem nmf_exModel_system_exists {T : ℝ} (hT : 0 ≤ T) {m₀ : Fin 2 → Fin 2 → ℝ}
    (hm₀ : ∀ i, SargentStachurski.ContinuousTime.IsDistribution (m₀ i)) :
    ∃ u m vh, nmf_IsSystem nmf_exModel T m₀ u m vh ∧ ∀ i t x, vh i t x = vh i 0 x := by
  refine nmf_system_exists_uncontrolled _ _ _ _ _ _ (fun _ x y => if x = y then -1 else 1)
    (fun _ _ _ _ => rfl) (fun x => ?_) (fun _ x => continuous_apply x) hT hm₀
  obtain ⟨v, hv⟩ := nmf_lq_nashPt_exists_box (1 / 2) 1 (fun _ => ((x : ℕ) : ℝ)) zero_le_one
  exact ⟨_, nmf_isNashPt_subtype hv⟩

/-- BFY, (9.19)–(9.22), pp. 93–94 [level (a)]: **non-vacuity: a mean field Nash equilibrium
exists in the example** (`eq_9_5` applied to `nmf_exModel_system_exists`). -/
theorem nmf_exModel_mfNash_exists {T : ℝ} (hT : 0 ≤ T) {m₀ : Fin 2 → Fin 2 → ℝ}
    (hm₀ : ∀ i, SargentStachurski.ContinuousTime.IsDistribution (m₀ i)) :
    ∃ vh m, nmf_IsMFNash nmf_exModel T m₀ vh m := by
  obtain ⟨u, m, vh, hs, -⟩ := nmf_exModel_system_exists hT hm₀
  exact ⟨vh, m, eq_9_5 nmf_exModel hT hs⟩

end BFY.NashMeanField
