/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Strict
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Exploiting monotonicity and concavity on the grid (HM, §7.2, pp. 374–378)

Heer and Maußner speed up the maximisation step of value function iteration in three ways.

* **Monotonicity** (p. 374): since the policy is monotone, the search for `j*ᵢ` can start at
  `j*_{i−1}`. We prove the discrete statement directly: for the return
  `u(f(Kᵢ) − K_j) + β v_j` with `u` strictly concave on `[0, ∞)` and `f(Kᵢ) < f(K_{i′})`, every
  maximiser at `i` lies weakly below every maximiser at `i′` (`gridsearch_monotone_argmax`).
  This holds for every continuation vector `v`, hence for every iterate `v^s` of value function
  iteration, not only for the solution, which is what the search restriction of Algorithm 7.2.2
  needs.
* **Concavity** (p. 374): a concave function on a grid is first increasing and then
  decreasing. We prove that every concave sequence has a peak (strictly increasing before it,
  weakly decreasing after it), which is all that the binary search of Algorithm 7.2.1 uses,
  and that `φ(K′) = u(f(K) − K′) + β v(K′)` is concave on an equally spaced grid when `u` is
  concave and `v` is a concave sequence.
* **Interpolation** (p. 378): if `K_j` maximises a concave `φ` on the grid, then no point outside
  `[K_{j−1}, K_{j+1}]` does better (and, for strictly concave `φ`, every maximiser lies in that
  bracket); the linear interpolant (7.5) is a convex combination of neighbouring grid values, so
  it is continuous, reproduces the nodes, and is nonexpansive in the sup norm.

Departure: the book derives the concavity of `φ` from the strict concavity of the continuous
value function (footnote 4); on the grid the iterates `v^s` need not be concave sequences, so we
state the grid facts under explicit concavity hypotheses.
-/

namespace HM.ValueFunctionIteration

/-! ### Monotone search (p. 374) -/

/-- Strict concavity, four-point form: if `x₁ < x₂ < x₄` with `x₁ + x₄ = x₂ + x₃` in a set
where `u` is strictly concave, then `u(x₁) + u(x₄) < u(x₂) + u(x₃)`. -/
theorem gridsearch_four_point {u : ℝ → ℝ} {s : Set ℝ} (hu : StrictConcaveOn ℝ s u)
    {x₁ x₂ x₃ x₄ : ℝ} (h₁ : x₁ ∈ s) (h₄ : x₄ ∈ s) (h12 : x₁ < x₂) (h24 : x₂ < x₄)
    (hsum : x₁ + x₄ = x₂ + x₃) :
    u x₁ + u x₄ < u x₂ + u x₃ := by
  set t := (x₄ - x₂) / (x₄ - x₁) with ht
  have hd : 0 < x₄ - x₁ := by linarith
  have ht0 : 0 < t := div_pos (by linarith) hd
  have ht1 : t < 1 := (div_lt_one hd).2 (by linarith)
  have e2 : t * x₁ + (1 - t) * x₄ = x₂ := by
    rw [ht]; field_simp; ring
  have e3 : (1 - t) * x₁ + t * x₄ = x₃ := by
    have hx3 : x₃ = x₁ + x₄ - x₂ := by linarith
    rw [ht, hx3]; field_simp; ring
  have hne : x₁ ≠ x₄ := by linarith
  have a2 := hu.2 h₁ h₄ hne ht0 (by linarith : 0 < 1 - t) (by ring)
  have a3 := hu.2 h₁ h₄ hne (by linarith : 0 < 1 - t) ht0 (by ring)
  simp only [smul_eq_mul] at a2 a3
  rw [e2] at a2
  rw [e3] at a3
  linarith

/-- HM, p. 374: the monotonicity of the policy on the grid. Let `u` be strictly concave on
`[0, ∞)`, let `v` be any vector of continuation values, and let `aᵢ < a_{i′}` be the resources
`f(Kᵢ) < f(K_{i′})`. If `K_j` maximises `u(aᵢ − K) + βv(K)` over grid points `K ≤ aᵢ` and `K_{j′}`
maximises `u(a_{i′} − K) + βv(K)` over grid points `K ≤ a_{i′}`, then `K_j ≤ K_{j′}`. -/
theorem gridsearch_monotone_argmax {ι : Type*} {u : ℝ → ℝ} (hu : StrictConcaveOn ℝ (Set.Ici 0) u)
    (K v : ι → ℝ) (β a a' : ℝ) (haa' : a < a') {j j' : ι} (hj : K j ≤ a)
    (hmax : ∀ k, K k ≤ a → u (a - K k) + β * v k ≤ u (a - K j) + β * v j)
    (hmax' : ∀ k, K k ≤ a' → u (a' - K k) + β * v k ≤ u (a' - K j') + β * v j') :
    K j ≤ K j' := by
  by_contra hlt
  push Not at hlt
  have h1 := hmax j' (by linarith)
  have h2 := hmax' j (by linarith)
  have h4 := gridsearch_four_point hu (x₁ := a - K j) (x₂ := a - K j') (x₃ := a' - K j)
    (x₄ := a' - K j') (by simp only [Set.mem_Ici]; linarith)
    (by simp only [Set.mem_Ici]; linarith) (by linarith) (by linarith) (by ring)
  linarith

/-- HM, p. 374 (Algorithm 7.2.2, Step 3): the search restriction loses no maximiser. If `j*`
maximises at the grid point `K_{i−1}` and `f(K_{i−1}) < f(Kᵢ)`, then on a strictly increasing
grid every maximiser at `Kᵢ` lies in `{j*, j* + 1, …, n}`. -/
theorem gridsearch_search_restriction {n : ℕ} {u : ℝ → ℝ} (hu : StrictConcaveOn ℝ (Set.Ici 0) u)
    {K : Fin n → ℝ} (hK : StrictMono K) (v : Fin n → ℝ) (β a a' : ℝ) (haa' : a < a')
    {jstar j : Fin n} (hjs : K jstar ≤ a)
    (hmax : ∀ k, K k ≤ a → u (a - K k) + β * v k ≤ u (a - K jstar) + β * v jstar)
    (hmax' : ∀ k, K k ≤ a' → u (a' - K k) + β * v k ≤ u (a' - K j) + β * v j) :
    jstar ≤ j :=
  hK.le_iff_le.1 (gridsearch_monotone_argmax hu K v β a a' haa' hjs hmax hmax')

/-! ### Concave sequences have a peak (p. 374) -/

/-- A sequence is concave on the index range `[a, b]`: its increments are nonincreasing. -/
def IsConcaveSeq (g : ℕ → ℝ) (a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i + 2 ≤ b → g (i + 2) - g (i + 1) ≤ g (i + 1) - g i

/-- `p ∈ [a, b]` is a peak of `g` on `[a, b]`: `g` strictly increases up to `p` and weakly
decreases after `p`. -/
def HasPeak (g : ℕ → ℝ) (a b p : ℕ) : Prop :=
  a ≤ p ∧ p ≤ b ∧ (∀ i, a ≤ i → i < p → g i < g (i + 1)) ∧
    (∀ i, p ≤ i → i < b → g (i + 1) ≤ g i)

/-- Before its peak a sequence with a peak stays below the peak value. -/
theorem gridsearch_peak_increasing {g : ℕ → ℝ} {a b p : ℕ} (h : HasPeak g a b p) :
    ∀ k, a ≤ k → k ≤ p → g k ≤ g p := by
  intro k hak hkp
  have key : ∀ m, k ≤ m → m ≤ p → g k ≤ g m := by
    intro m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ m hkm ih =>
      intro hm
      have := h.2.2.1 m (by omega) (by omega)
      linarith [ih (by omega)]
  exact key p hkp le_rfl

/-- After its peak a sequence with a peak stays below the peak value. -/
theorem gridsearch_peak_decreasing {g : ℕ → ℝ} {a b p : ℕ} (h : HasPeak g a b p) :
    ∀ k, p ≤ k → k ≤ b → g k ≤ g p := by
  intro k hpk
  induction k, hpk using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ m hpm ih =>
    intro hm
    have := h.2.2.2 m hpm (by omega)
    linarith [ih (by omega)]

/-- HM, p. 374: a peak is a maximiser on `[a, b]`. -/
theorem gridsearch_peak_max {g : ℕ → ℝ} {a b p : ℕ} (h : HasPeak g a b p) :
    ∀ k, a ≤ k → k ≤ b → g k ≤ g p := by
  intro k hak hkb
  rcases le_total k p with hkp | hpk
  · exact gridsearch_peak_increasing h k hak hkp
  · exact gridsearch_peak_decreasing h k hpk hkb

/-- HM, p. 374: "a concave function defined over a grid of `n` points takes its maximum either at
one of the boundary points or in the interior; it is first increasing and then decreasing".
Every concave sequence on `[a, b]` (`a ≤ b`) has a peak. -/
theorem gridsearch_concave_hasPeak {g : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) (hg : IsConcaveSeq g a b) :
    ∃ p, HasPeak g a b p := by
  classical
  have hex : ∃ i, a ≤ i ∧ (i = b ∨ g (i + 1) ≤ g i) := ⟨b, hab, Or.inl rfl⟩
  let p := Nat.find hex
  have hp : a ≤ p ∧ (p = b ∨ g (p + 1) ≤ g p) := Nat.find_spec hex
  have hmin : ∀ i, i < p → ¬ (a ≤ i ∧ (i = b ∨ g (i + 1) ≤ g i)) := fun i hi => Nat.find_min hex hi
  have hpb : p ≤ b := Nat.find_min' hex ⟨hab, Or.inl rfl⟩
  refine ⟨p, hp.1, hpb, fun i hai hip => ?_, fun i hpi hib => ?_⟩
  · have := hmin i hip
    push Not at this
    exact (this hai).2
  · -- the increments from `p` on are `≤ 0`
    have hdp : p < b → g (p + 1) - g p ≤ 0 := by
      intro hpb'
      rcases hp.2 with h | h
      · omega
      · linarith
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpi
    induction d with
    | zero => simpa using hdp hib
    | succ d ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := hg (p + d) (by omega) (by omega)
      have e1 : p + (d + 1) + 1 = p + d + 2 := by ring
      have e2 : p + (d + 1) = p + d + 1 := by ring
      rw [e1, e2]
      linarith

/-- HM, (7.2), p. 374, on an equally spaced grid `K_j = K₁ + jΔ`: if `u` is concave on
`[0, ∞)` and `v` is concave, then `φ_j = u(a − K_j) + β v_j` has nonpositive second
differences wherever `a − K_{j+2} ≥ 0` (so `φ` is a concave sequence on the feasible indices). -/
theorem gridsearch_phi_concave {u : ℝ → ℝ} (hu : ConcaveOn ℝ (Set.Ici 0) u) {K₁ Δ a β : ℝ}
    (hβ : 0 ≤ β) (v : ℕ → ℝ) {j : ℕ} (hv : v (j + 2) - v (j + 1) ≤ v (j + 1) - v j)
    (hfeas : 0 ≤ a - (K₁ + ((j : ℝ) + 2) * Δ)) (hΔ : 0 ≤ Δ) :
    (u (a - (K₁ + ((j : ℝ) + 2) * Δ)) + β * v (j + 2)) -
        (u (a - (K₁ + ((j : ℝ) + 1) * Δ)) + β * v (j + 1)) ≤
      (u (a - (K₁ + ((j : ℝ) + 1) * Δ)) + β * v (j + 1)) -
        (u (a - (K₁ + (j : ℝ) * Δ)) + β * v j) := by
  set x := a - (K₁ + ((j : ℝ) + 2) * Δ) with hx
  have hm : a - (K₁ + ((j : ℝ) + 1) * Δ) = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (x + 2 * Δ) := by
    simp only [smul_eq_mul, hx]; ring
  have hy : a - (K₁ + (j : ℝ) * Δ) = x + 2 * Δ := by rw [hx]; ring
  have hc := hu.2 (Set.mem_Ici.2 hfeas) (Set.mem_Ici.2 (by linarith : 0 ≤ x + 2 * Δ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [← hm] at hc
  rw [hy]
  simp only [smul_eq_mul] at hc
  nlinarith

/-! ### Bracketing the continuous maximiser (p. 378) -/

/-- One-sided bracket: if `φ` is concave on `s`, `x₀ < x₁ < x` lie in `s` and
`φ(x₁) ≤ φ(x₀)`, then `φ(x) ≤ φ(x₀)`. -/
theorem gridsearch_bracket_right {φ : ℝ → ℝ} {s : Set ℝ} (hφ : ConcaveOn ℝ s φ) {x₀ x₁ x : ℝ}
    (h₀ : x₀ ∈ s) (hx : x ∈ s) (h01 : x₀ < x₁) (h1x : x₁ < x) (hφ1 : φ x₁ ≤ φ x₀) :
    φ x ≤ φ x₀ := by
  by_contra hcon
  push Not at hcon
  set t := (x - x₁) / (x - x₀) with ht
  have hd : 0 < x - x₀ := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht1 : t < 1 := (div_lt_one hd).2 (by linarith)
  have e : t * x₀ + (1 - t) * x = x₁ := by rw [ht]; field_simp; ring
  have hc := hφ.2 h₀ hx ht0 (by linarith : 0 ≤ 1 - t) (by ring)
  simp only [smul_eq_mul] at hc
  rw [e] at hc
  nlinarith

/-- One-sided bracket to the left: if `x < x₁ < x₀` and `φ(x₁) ≤ φ(x₀)` then `φ(x) ≤ φ(x₀)`. -/
theorem gridsearch_bracket_left {φ : ℝ → ℝ} {s : Set ℝ} (hφ : ConcaveOn ℝ s φ) {x₀ x₁ x : ℝ}
    (h₀ : x₀ ∈ s) (hx : x ∈ s) (h10 : x₁ < x₀) (hx1 : x < x₁) (hφ1 : φ x₁ ≤ φ x₀) :
    φ x ≤ φ x₀ := by
  have hφ' : ConcaveOn ℝ (-s) (fun y => φ (-y)) := by
    refine ⟨hφ.1.neg, fun a ha b hb μ ν hμ hν hμν => ?_⟩
    have := hφ.2 ha hb hμ hν hμν
    simp only [smul_eq_mul, neg_add, mul_neg] at this ⊢
    exact this
  have := gridsearch_bracket_right hφ' (x₀ := -x₀) (x₁ := -x₁) (x := -x)
    (by simpa using h₀) (by simpa using hx) (by linarith) (by linarith) (by simpa using hφ1)
  simpa using this

/-- HM, p. 378: if the grid point `K_j` maximises the concave function `φ` among its neighbours
`K_{j−1} < K_j < K_{j+1}`, then no point outside `[K_{j−1}, K_{j+1}]` gives a larger value:
the continuous maximiser can be searched for in `[K_{j−1}, K_{j+1}]`. -/
theorem gridsearch_bracket {φ : ℝ → ℝ} {s : Set ℝ} (hφ : ConcaveOn ℝ s φ) {xl xj xu x : ℝ}
    (hj : xj ∈ s) (hx : x ∈ s) (hlj : xl < xj) (hju : xj < xu) (hl : φ xl ≤ φ xj)
    (hu : φ xu ≤ φ xj) (hout : x ∉ Set.Icc xl xu) : φ x ≤ φ xj := by
  simp only [Set.mem_Icc, not_and_or, not_le] at hout
  rcases hout with h | h
  · exact gridsearch_bracket_left hφ hj hx hlj h hl
  · exact gridsearch_bracket_right hφ hj hx hju h hu

/-- HM, p. 378, strict form: for strictly concave `φ`, every maximiser of `φ` on `s` lies in the
bracket `[K_{j−1}, K_{j+1}]` around the grid maximiser `K_j`. -/
theorem gridsearch_bracket_strict {φ : ℝ → ℝ} {s : Set ℝ} (hφ : StrictConcaveOn ℝ s φ)
    {xl xj xu x : ℝ} (hj : xj ∈ s) (hlj : xl < xj) (hju : xj < xu)
    (hl : φ xl ≤ φ xj) (hu : φ xu ≤ φ xj) (hx : x ∈ s) (hmax : ∀ y ∈ s, φ y ≤ φ x) :
    x ∈ Set.Icc xl xu := by
  by_contra hout
  have hle := gridsearch_bracket hφ.concaveOn hj hx hlj hju hl hu hout
  have hxj : x ≠ xj := by
    rintro rfl
    exact hout ⟨hlj.le, hju.le⟩
  have heq : φ x = φ xj := le_antisymm hle (hmax xj hj)
  -- the midpoint of `x` and `xj` would do strictly better
  have hc := hφ.2 hx hj hxj (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • xj ∈ s :=
    hφ.1 hx hj (by norm_num) (by norm_num) (by norm_num)
  have := hmax _ hmid
  simp only [smul_eq_mul] at hc this
  linarith

/-! ### Linear interpolation between grid points (7.5), p. 378 -/

/-- HM, (7.5), p. 378: the linear interpolant between `(Kᵢ, vᵢ)` and `(K_{i+1}, v_{i+1})`. -/
noncomputable def linInterp (k₀ k₁ v₀ v₁ x : ℝ) : ℝ :=
  v₀ + (v₁ - v₀) * ((x - k₀) / (k₁ - k₀))

/-- The interpolant reproduces the left node. -/
theorem gridsearch_linInterp_left (k₀ k₁ v₀ v₁ : ℝ) : linInterp k₀ k₁ v₀ v₁ k₀ = v₀ := by
  simp [linInterp]

/-- The interpolant reproduces the right node. -/
theorem gridsearch_linInterp_right {k₀ k₁ : ℝ} (h : k₀ < k₁) (v₀ v₁ : ℝ) :
    linInterp k₀ k₁ v₀ v₁ k₁ = v₁ := by
  have : k₁ - k₀ ≠ 0 := by linarith
  simp [linInterp, div_self this]

/-- HM, p. 378: the linear interpolant is continuous. -/
theorem gridsearch_linInterp_continuous (k₀ k₁ v₀ v₁ : ℝ) :
    Continuous (linInterp k₀ k₁ v₀ v₁) := by
  unfold linInterp
  fun_prop

/-- The interpolant is the convex combination `(1 − t)vᵢ + t v_{i+1}`,
`t = (x − Kᵢ)/(K_{i+1} − Kᵢ) ∈ [0, 1]` on the bracket. -/
theorem gridsearch_linInterp_convex {k₀ k₁ x : ℝ} (h : k₀ < k₁) (hx : x ∈ Set.Icc k₀ k₁)
    (v₀ v₁ : ℝ) : ∃ t ∈ Set.Icc (0 : ℝ) 1, linInterp k₀ k₁ v₀ v₁ x = (1 - t) * v₀ + t * v₁ := by
  have hd : 0 < k₁ - k₀ := by linarith
  refine ⟨(x - k₀) / (k₁ - k₀), ⟨div_nonneg (by linarith [hx.1]) hd.le,
    (div_le_one hd).2 (by linarith [hx.2])⟩, ?_⟩
  unfold linInterp
  ring

/-- The interpolant is nonexpansive in the node values: on the bracket,
`|v̂(x) − ŵ(x)| ≤ max(|vᵢ − wᵢ|, |v_{i+1} − w_{i+1}|)`. This is what makes the interpolated
iteration (7.13) a contraction. -/
theorem gridsearch_linInterp_nonexpansive {k₀ k₁ x : ℝ} (h : k₀ < k₁) (hx : x ∈ Set.Icc k₀ k₁)
    (v₀ v₁ w₀ w₁ : ℝ) :
    |linInterp k₀ k₁ v₀ v₁ x - linInterp k₀ k₁ w₀ w₁ x| ≤ max |v₀ - w₀| |v₁ - w₁| := by
  have hd : 0 < k₁ - k₀ := by linarith
  set t := (x - k₀) / (k₁ - k₀) with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith [hx.1]) hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).2 (by linarith [hx.2])
  have e : linInterp k₀ k₁ v₀ v₁ x - linInterp k₀ k₁ w₀ w₁ x =
      (1 - t) * (v₀ - w₀) + t * (v₁ - w₁) := by
    unfold linInterp
    rw [← ht]
    ring
  rw [e]
  calc |(1 - t) * (v₀ - w₀) + t * (v₁ - w₁)|
      ≤ |(1 - t) * (v₀ - w₀)| + |t * (v₁ - w₁)| := abs_add_le _ _
    _ = (1 - t) * |v₀ - w₀| + t * |v₁ - w₁| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t), abs_of_nonneg ht0]
    _ ≤ (1 - t) * max |v₀ - w₀| |v₁ - w₁| + t * max |v₀ - w₀| |v₁ - w₁| := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = max |v₀ - w₀| |v₁ - w₁| := by ring

end HM.ValueFunctionIteration
