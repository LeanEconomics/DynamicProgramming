/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMPerturbationTools.Canonical
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Certainty equivalence of the first-order perturbation solution

HM, §2.6.2, pp. 100–102, footnote 14 and Appendix A.4, pp. 113–114, for the canonical model
(2.21) with the policies (2.23) and the composite system (2.25) (`CanonicalModel`).

* (2.30a)–(2.30b): the linear approximation of the policies at the deterministic steady state
  (`ceLinear`, `ce_linear_at_zero`).
* The `σ`-derivative of (2.25) at the steady state: the printed first line with the shock terms
  `g_{y'}h^y_zΩε` and `g_{z'}Ωε` (`ce_sigma_system_E`), and, since `E ε = 0`, the second line, the
  linear homogeneous system
  `g_{x'}h^x_σ + g_{y'}h^y_xh^x_σ + g_{y'}h^y_σ + g_yh^y_σ = 0` (`ce_sigma_system`).
* **(2.32a)**: if its coefficient matrix `[a | b]` (footnote 14) is nonsingular then
  `h^x_σ = 0` and `h^y_σ = 0` (`eq_2_32a`); `a`, `b` are `g_{x'} + g_{y'}h^y_x` and
  `g_{y'} + g_y` (`ce_footnote14_split`).
* The `σ`-direction averages (`ce_sigma_dir_avg`), the derivative of (2.25) along any line
  (`ceDirDeriv`, `ce_hasDerivAt_line`, `ce_dir_zero`).
* **(2.32b)**: differentiating (2.31a)–(2.31b) with respect to `σ` at the steady state, taking
  expectations and using `h_σ = 0`, gives the linear homogeneous system of p. 102 in
  `(h^x_{wσ}, h^y_{wσ})` (`ce_sigma_w_system`, with the averaging step `ce_avg_second`); given
  that it has only the trivial solution, `h^x_{wσ} = 0` and `h^y_{wσ} = 0` (`eq_2_32b`).
* **(2.32c), Appendix A.4**: the third-order systems printed in the text are linear and
  homogeneous in `h_{wwσ}`; given uniqueness their solution is zero (`eq_2_32c_of_system`).

**Corrections (footnote 14, p. 101).** The text argues that rank deficiency "would, e.g., require
`b_{ik} = 0` for some `k`", so that `y_k` would not occur in (2.21a). Both steps fail:
(i) a singular `[a | b]` need not have a zero column (`ce_footnote14_singular`);
(ii) `b_{·k} = g_{y'_k} + g_{y_k} = 0` does not mean that `y_k` is absent (it occurs at `t` and
`t + 1` with opposite signs); and nonsingularity is not automatic: a model with every variable
present whose solution has `h^x_σ = 1 ≠ 0` (`ce_sigma_not_forced`), so (2.32a) needs its rank
hypothesis.

**Departures.** Expectations are over a finitely supported shock (`IsCanonShock`) so that the
derivative of `E_t g` is the expectation of the derivative; the book does not discuss the
interchange. `h_{wσ}` is the `σ`-derivative of `h_w`, `fderiv (fderiv h) (x̄, 0, 0) (0, 0, 1)`;
`eq_2_32b` also gives the other order by Young's theorem. The derivation of the third-order
systems of (2.32c), A.4 and Problem 2.4 by differentiating (2.25) three times is not formalised;
their linear-algebra conclusion is.
-/

namespace HM.PerturbationTools

open Matrix

namespace CanonicalModel

variable {nx ny nz : ℕ} (M : CanonicalModel nx ny nz)

/-- **HM, (2.30a)–(2.30b)**, p. 100: the linear approximation of a policy `h` at the steady
state `(x̄, 0, 0)`: `h(x̄, 0, 0) + h_x(x − x̄) + h_z z + h_σσ`. -/
noncomputable def ceLinear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : CanonArg nx nz → F) (xb : Fin nx → ℝ) (w : CanonArg nx nz) : F :=
  h (xb, 0, 0) + fderiv ℝ h (xb, 0, 0) (w.1 - xb, w.2.1, w.2.2)

omit M in
/-- HM, (2.30), p. 100: at the steady state the linear approximation reproduces `h(x̄, 0, 0)`,
and it depends on `σ` only through `h_σσ`. -/
theorem ce_linear_at_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : CanonArg nx nz → F) (xb : Fin nx → ℝ) (x : Fin nx → ℝ) (z : Fin nz → ℝ) (σ : ℝ) :
    ceLinear h xb (xb, 0, 0) = h (xb, 0, 0) ∧
      ceLinear h xb (x, z, σ) = ceLinear h xb (x, z, 0) + σ • fderiv ℝ h (xb, 0, 0) (0, 0, 1) := by
  constructor
  · simp only [ceLinear, sub_self]
    rw [show ((0, 0, 0) : CanonArg nx nz) = 0 from rfl, map_zero, add_zero]
  · simp only [ceLinear]
    have e : ((x - xb, z, σ) : CanonArg nx nz) =
        (x - xb, z, 0) + σ • ((0, 0, 1) : CanonArg nx nz) := by
      ext <;> simp
    rw [e, map_add, map_smul, add_assoc]

/-- The derivative in `σ` of `s_t` of (2.25) at the steady state for the shock value `ε = e`:
`(h^x_σ, h^y_xh^x_σ + h^y_zΩe + h^y_σ, Ωe, 0, h^y_σ, 0)`, written with the Fréchet derivatives
`Dhx`, `Dhy` of the policies at `(x̄, 0, 0)`. -/
noncomputable def ceSigmaDir (Dhx : CanonArg nx nz →L[ℝ] Fin nx → ℝ)
    (Dhy : CanonArg nx nz →L[ℝ] Fin ny → ℝ) (e : Fin nz → ℝ) : CanonState nx ny nz :=
  (Dhx (0, 0, 1), Dhy (Dhx (0, 0, 1), M.Om *ᵥ e, 1), M.Om *ᵥ e, 0, Dhy (0, 0, 1), 0)

/-- The curve `σ ↦ s_t(x̄, 0, σ)` of (2.25) has derivative `ceSigmaDir` at `σ = 0`. -/
theorem ce_hasDerivAt_curve {hx : CanonArg nx nz → Fin nx → ℝ}
    {hy : CanonArg nx nz → Fin ny → ℝ} {xb : Fin nx → ℝ} (hxb : hx (xb, 0, 0) = xb)
    {Dhx : CanonArg nx nz →L[ℝ] Fin nx → ℝ} {Dhy : CanonArg nx nz →L[ℝ] Fin ny → ℝ}
    (hhx : HasFDerivAt hx Dhx (xb, 0, 0)) (hhy : HasFDerivAt hy Dhy (xb, 0, 0))
    (e : Fin nz → ℝ) :
    HasDerivAt (fun σ : ℝ => M.canonComposite hx hy (xb, 0, σ) e)
      (M.ceSigmaDir Dhx Dhy e) 0 := by
  have hc : HasDerivAt (fun σ : ℝ => ((xb, 0, σ) : CanonArg nx nz)) (0, 0, 1) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have hX : HasDerivAt (fun σ : ℝ => hx (xb, 0, σ)) (Dhx (0, 0, 1)) 0 :=
    hhx.comp_hasDerivAt (0 : ℝ) hc
  have hN : HasDerivAt (fun σ : ℝ => M.canonNext (xb, 0, σ) e) (M.Om *ᵥ e) 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (M.Om *ᵥ e)
    have h2 := HasDerivAt.fun_add (hasDerivAt_const (0 : ℝ) (M.R *ᵥ (0 : Fin nz → ℝ))) h1
    exact HasDerivAt.congr_deriv h2 (by simp)
  have hq : HasDerivAt (fun σ : ℝ => ((hx (xb, 0, σ), M.canonNext (xb, 0, σ) e, σ) :
      CanonArg nx nz)) (Dhx (0, 0, 1), M.Om *ᵥ e, 1) 0 :=
    hX.prodMk (hN.prodMk (hasDerivAt_id _))
  have hq0 : ((hx (xb, 0, (0 : ℝ)), M.canonNext (xb, 0, (0 : ℝ)) e, (0 : ℝ)) :
      CanonArg nx nz) = (xb, 0, 0) := by
    simp [canonNext, hxb]
  have hhy' : HasFDerivAt hy Dhy ((hx (xb, 0, (0 : ℝ)), M.canonNext (xb, 0, (0 : ℝ)) e,
      (0 : ℝ)) : CanonArg nx nz) := by rw [hq0]; exact hhy
  have hY' : HasDerivAt (fun σ : ℝ => hy (hx (xb, 0, σ), M.canonNext (xb, 0, σ) e, σ))
      (Dhy (Dhx (0, 0, 1), M.Om *ᵥ e, 1)) 0 := hhy'.comp_hasDerivAt (0 : ℝ) hq
  have hY : HasDerivAt (fun σ : ℝ => hy (xb, 0, σ)) (Dhy (0, 0, 1)) 0 :=
    hhy.comp_hasDerivAt (0 : ℝ) hc
  exact hX.prodMk (hY'.prodMk (hN.prodMk ((hasDerivAt_const _ _).prodMk
    (hY.prodMk (hasDerivAt_const _ _)))))

/-- HM, p. 100, first line of the display: differentiating (2.25) with respect to `σ` at the
steady state gives `E_t[g_{x'}h^x_σ + g_{y'}(h^y_xh^x_σ + h^y_zΩε + h^y_σ) + g_{z'}Ωε +
g_yh^y_σ] = 0`, i.e. `∑ₖ pₖ Dg(s_σ(εₖ)) = 0`. -/
theorem ce_sigma_system_E {hx : CanonArg nx nz → Fin nx → ℝ}
    {hy : CanonArg nx nz → Fin ny → ℝ} {K : ℕ} {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ}
    (hsol : M.IsCanonSolution hx hy p e) {xb : Fin nx → ℝ} {yb : Fin ny → ℝ}
    (hxb : hx (xb, 0, 0) = xb) (hyb : hy (xb, 0, 0) = yb)
    {Dg : CanonState nx ny nz →L[ℝ] Fin (nx + ny) → ℝ} {Dhx : CanonArg nx nz →L[ℝ] Fin nx → ℝ}
    {Dhy : CanonArg nx nz →L[ℝ] Fin ny → ℝ} (hg : HasFDerivAt M.g Dg (xb, yb, 0, xb, yb, 0))
    (hhx : HasFDerivAt hx Dhx (xb, 0, 0)) (hhy : HasFDerivAt hy Dhy (xb, 0, 0)) :
    ∑ k, p k • Dg (M.ceSigmaDir Dhx Dhy (e k)) = 0 := by
  have hs0 : ∀ k, M.canonComposite hx hy (xb, 0, (0 : ℝ)) (e k) = (xb, yb, 0, xb, yb, 0) := by
    intro k
    simp [canonComposite, canonNext, hxb, hyb]
  have hd : ∀ k, HasDerivAt (fun σ : ℝ => M.g (M.canonComposite hx hy (xb, 0, σ) (e k)))
      (Dg (M.ceSigmaDir Dhx Dhy (e k))) 0 := by
    intro k
    have hg' : HasFDerivAt M.g Dg (M.canonComposite hx hy (xb, 0, (0 : ℝ)) (e k)) := by
      rw [hs0]; exact hg
    exact hg'.comp_hasDerivAt (0 : ℝ) (M.ce_hasDerivAt_curve hxb hhx hhy (e k))
  have hsum : HasDerivAt (fun σ : ℝ => M.canonResidual hx hy p e (xb, 0, σ))
      (∑ k, p k • Dg (M.ceSigmaDir Dhx Dhy (e k))) 0 := by
    unfold canonResidual
    exact HasDerivAt.fun_sum fun k _ => (hd k).const_smul (p k)
  have h0 : HasDerivAt (fun σ : ℝ => M.canonResidual hx hy p e (xb, 0, σ)) 0 0 := by
    have : (fun σ : ℝ => M.canonResidual hx hy p e (xb, 0, σ)) = fun _ => 0 :=
      funext fun σ => hsol (xb, 0, σ)
    rw [this]
    exact hasDerivAt_const _ _
  exact hsum.unique h0

/-- HM, p. 100: averaging the `σ`-directions over the shock: with `∑ pₖ = 1` and `E ε = 0`,
`∑ₖ pₖ s_σ(εₖ) = (h^x_σ, h^y_xh^x_σ + h^y_σ, 0, 0, h^y_σ, 0)`. -/
theorem ce_sigma_dir_avg {K : ℕ} {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ} (hp1 : ∑ k, p k = 1)
    (hp0 : ∑ k, p k • e k = 0) (Dhx : CanonArg nx nz →L[ℝ] Fin nx → ℝ)
    (Dhy : CanonArg nx nz →L[ℝ] Fin ny → ℝ) :
    ∑ k, p k • M.ceSigmaDir Dhx Dhy (e k) =
      (Dhx (0, 0, 1), Dhy (Dhx (0, 0, 1), 0, 0) + Dhy (0, 0, 1), 0, 0, Dhy (0, 0, 1), 0) := by
  let L : (Fin nz → ℝ) →ₗ[ℝ] CanonState nx ny nz :=
    { toFun := fun v => (0, Dhy (0, M.Om *ᵥ v, 0), M.Om *ᵥ v, 0, 0, 0)
      map_add' := fun a b => by
        simp only [mulVec_add]
        rw [show ((0 : Fin nx → ℝ), M.Om *ᵥ a + M.Om *ᵥ b, (0 : ℝ)) =
          ((0 : Fin nx → ℝ), M.Om *ᵥ a, (0 : ℝ)) + (0, M.Om *ᵥ b, 0) by ext <;> simp, map_add]
        ext <;> simp
      map_smul' := fun c a => by
        simp only [mulVec_smul, RingHom.id_apply]
        rw [show ((0 : Fin nx → ℝ), c • M.Om *ᵥ a, (0 : ℝ)) =
          c • ((0 : Fin nx → ℝ), M.Om *ᵥ a, (0 : ℝ)) by ext <;> simp, map_smul]
        ext <;> simp }
  have hsplit : ∀ k, M.ceSigmaDir Dhx Dhy (e k) =
      (Dhx (0, 0, 1), Dhy (Dhx (0, 0, 1), 0, 0) + Dhy (0, 0, 1), 0, 0, Dhy (0, 0, 1), 0) +
        L (e k) := by
    intro k
    simp only [ceSigmaDir, L, LinearMap.coe_mk, AddHom.coe_mk]
    have e1 : ((Dhx (0, 0, 1), M.Om *ᵥ e k, (1 : ℝ)) : CanonArg nx nz) =
        (Dhx (0, 0, 1), 0, 0) + (0, 0, 1) + (0, M.Om *ᵥ e k, 0) := by ext <;> simp
    rw [e1, map_add, map_add]
    ext <;> simp
  simp only [hsplit, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hp1, one_smul]
  have hL : ∑ k, p k • L (e k) = L (∑ k, p k • e k) := by
    rw [map_sum]
    simp only [map_smul]
  rw [hL, hp0, map_zero, add_zero]

/-- **HM, p. 100**, second line of the display: with `E ε = 0` (2.21d) the shock terms drop out
and the `σ`-derivative of (2.25) is the linear homogeneous system
`g_{x'}h^x_σ + g_{y'}(h^y_xh^x_σ + h^y_σ) + g_yh^y_σ = 0`. -/
theorem ce_sigma_system {hx : CanonArg nx nz → Fin nx → ℝ} {hy : CanonArg nx nz → Fin ny → ℝ}
    {K : ℕ} {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ} (hp1 : ∑ k, p k = 1)
    (hp0 : ∑ k, p k • e k = 0) (hsol : M.IsCanonSolution hx hy p e) {xb : Fin nx → ℝ}
    {yb : Fin ny → ℝ} (hxb : hx (xb, 0, 0) = xb) (hyb : hy (xb, 0, 0) = yb)
    {Dg : CanonState nx ny nz →L[ℝ] Fin (nx + ny) → ℝ} {Dhx : CanonArg nx nz →L[ℝ] Fin nx → ℝ}
    {Dhy : CanonArg nx nz →L[ℝ] Fin ny → ℝ} (hg : HasFDerivAt M.g Dg (xb, yb, 0, xb, yb, 0))
    (hhx : HasFDerivAt hx Dhx (xb, 0, 0)) (hhy : HasFDerivAt hy Dhy (xb, 0, 0)) :
    Dg (Dhx (0, 0, 1), Dhy (Dhx (0, 0, 1), 0, 0) + Dhy (0, 0, 1), 0, 0, Dhy (0, 0, 1), 0) = 0 := by
  have hE := M.ce_sigma_system_E hsol hxb hyb hg hhx hhy
  rw [← M.ce_sigma_dir_avg hp1 hp0 Dhx Dhy, map_sum]
  simpa only [map_smul] using hE

/-- **HM, (2.32a)**, p. 102: if the linear homogeneous system of `ce_sigma_system` has only the
trivial solution (its `[n(x) + n(y)] × [n(x) + n(y)]` coefficient matrix has full rank,
footnote 14), then `h^x_σ = 0` and `h^y_σ = 0`: the linear approximation (2.30) does not depend
on `σ` (certainty equivalence). -/
theorem eq_2_32a {hx : CanonArg nx nz → Fin nx → ℝ} {hy : CanonArg nx nz → Fin ny → ℝ}
    {K : ℕ} {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ} (hp1 : ∑ k, p k = 1)
    (hp0 : ∑ k, p k • e k = 0) (hsol : M.IsCanonSolution hx hy p e) {xb : Fin nx → ℝ}
    {yb : Fin ny → ℝ} (hxb : hx (xb, 0, 0) = xb) (hyb : hy (xb, 0, 0) = yb)
    {Dg : CanonState nx ny nz →L[ℝ] Fin (nx + ny) → ℝ} {Dhx : CanonArg nx nz →L[ℝ] Fin nx → ℝ}
    {Dhy : CanonArg nx nz →L[ℝ] Fin ny → ℝ} (hg : HasFDerivAt M.g Dg (xb, yb, 0, xb, yb, 0))
    (hhx : HasFDerivAt hx Dhx (xb, 0, 0)) (hhy : HasFDerivAt hy Dhy (xb, 0, 0))
    (hrank : ∀ a b, Dg (a, Dhy (a, 0, 0) + b, 0, 0, b, 0) = 0 → a = 0 ∧ b = 0) :
    Dhx (0, 0, 1) = 0 ∧ Dhy (0, 0, 1) = 0 :=
  hrank _ _ (M.ce_sigma_system hp1 hp0 hsol hxb hyb hg hhx hhy)

omit M in
/-- HM, footnote 14, p. 101: the coefficient map of the system splits as
`[a | b](h^x_σ, h^y_σ) = (g_{x'} + g_{y'}h^y_x)h^x_σ + (g_{y'} + g_y)h^y_σ`, where
`g_{x'}`, `g_{y'}`, `g_y` are `Dg` restricted to the `x'`, `y'`, `y` blocks. -/
theorem ce_footnote14_split (Dg : CanonState nx ny nz →L[ℝ] Fin (nx + ny) → ℝ)
    (Dhy : CanonArg nx nz →L[ℝ] Fin ny → ℝ) (a : Fin nx → ℝ) (b : Fin ny → ℝ) :
    Dg (a, Dhy (a, 0, 0) + b, 0, 0, b, 0) =
      (Dg (a, 0, 0, 0, 0, 0) + Dg (0, Dhy (a, 0, 0), 0, 0, 0, 0)) +
        (Dg (0, b, 0, 0, 0, 0) + Dg (0, 0, 0, 0, b, 0)) := by
  rw [← map_add, ← map_add, ← map_add]
  congr 1
  ext <;> simp

/-- **HM, footnote 14, p. 101: rank deficiency does not require a zero column `b_{·k}`.** For
`n(x) = n(y) = 1` the coefficient matrix `[a | b] = [[1, 1], [1, 1]]` (from
`g = (x' + y', x' + y')`, `h^y_x = 0`) is singular although its `b` column is `(1, 1) ≠ 0`. -/
theorem ce_footnote14_singular :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
    A.det = 0 ∧ (∀ i, A i 1 ≠ 0) ∧ A *ᵥ ![1, -1] = 0 := by
  intro A
  refine ⟨by simp [A, Matrix.det_fin_two], fun i => by fin_cases i <;> simp [A], ?_⟩
  ext i
  fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]

/-- **HM, (2.32a) needs its rank condition** (footnote 14). In the model `n(x) = n(y) = n(z) = 1`,
`g = (x' + y' − x − y, x' + y' − x − y)` (every variable occurs), the policies
`hˣ(x, z, σ) = x + σ`, `hʸ(x, z, σ) = −x` solve (2.25) for every shock, yet `h^x_σ = 1 ≠ 0`. -/
theorem ce_sigma_not_forced {K : ℕ} (p : Fin K → ℝ) (e : Fin K → Fin 1 → ℝ) :
    let M : CanonicalModel 1 1 1 :=
      ⟨fun s => ![s.1 0 + s.2.1 0 - s.2.2.2.1 0 - s.2.2.2.2.1 0,
        s.1 0 + s.2.1 0 - s.2.2.2.1 0 - s.2.2.2.2.1 0], 0, 1⟩
    M.IsCanonSolution (fun w => fun _ => w.1 0 + w.2.2) (fun w => fun _ => -w.1 0) p e ∧
      ∀ x : Fin 1 → ℝ, ∀ σ : ℝ,
        (fun w : CanonArg 1 1 => fun _ : Fin 1 => w.1 0 + w.2.2) (x, 0, σ) 0 = x 0 + σ := by
  intro M
  refine ⟨fun w => ?_, fun x σ => rfl⟩
  ext i
  fin_cases i <;> simp [M, canonResidual, canonComposite]

/-! ### The second step: `h_{wσ} = 0` -/

/-- The derivative of `s_t` of (2.25) at `w` in the direction `d = (dx, dz, dσ)` for the shock
value `e`: `(h^x_w d, h^y_w(h^x_w d, R dz + dσΩe, dσ), R dz + dσΩe, dx, h^y_w d, dz)` (the
derivatives of `hʸ` in the second entry at `(hˣ(w), Rz + σΩe, σ)`). -/
noncomputable def ceDirDeriv (hx : CanonArg nx nz → Fin nx → ℝ)
    (hy : CanonArg nx nz → Fin ny → ℝ) (e : Fin nz → ℝ) (w d : CanonArg nx nz) :
    CanonState nx ny nz :=
  (fderiv ℝ hx w d, fderiv ℝ hy (hx w, M.canonNext w e, w.2.2)
      (fderiv ℝ hx w d, M.R *ᵥ d.2.1 + d.2.2 • (M.Om *ᵥ e), d.2.2),
    M.R *ᵥ d.2.1 + d.2.2 • (M.Om *ᵥ e), d.1, fderiv ℝ hy w d, d.2.1)

/-- The chain rule for (2.25) along a line: `t ↦ s_t(w + td)` has derivative `ceDirDeriv` at
`t = 0`. -/
theorem ce_hasDerivAt_line {hx : CanonArg nx nz → Fin nx → ℝ}
    {hy : CanonArg nx nz → Fin ny → ℝ} (hxd : Differentiable ℝ hx) (hyd : Differentiable ℝ hy)
    (e : Fin nz → ℝ) (w d : CanonArg nx nz) :
    HasDerivAt (fun t : ℝ => M.canonComposite hx hy (w + t • d) e)
      (M.ceDirDeriv hx hy e w d) 0 := by
  have hc : HasDerivAt (fun t : ℝ => w + t • d) d 0 :=
    HasDerivAt.congr_deriv (((hasDerivAt_id (0 : ℝ)).smul_const d).const_add w) (by simp)
  have hX : HasDerivAt (fun t : ℝ => hx (w + t • d)) (fderiv ℝ hx w d) 0 :=
    (hxd w).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
  have hNe : ∀ t : ℝ, M.canonNext (w + t • d) e =
      M.canonNext w e + t • (M.R *ᵥ d.2.1 + d.2.2 • (M.Om *ᵥ e)) := by
    intro t
    simp only [canonNext, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, mulVec_add,
      mulVec_smul, add_smul, smul_add, smul_smul, smul_eq_mul]
    abel
  have hN : HasDerivAt (fun t : ℝ => M.canonNext (w + t • d) e)
      (M.R *ᵥ d.2.1 + d.2.2 • (M.Om *ᵥ e)) 0 := by
    simp only [hNe]
    exact HasDerivAt.congr_deriv (((hasDerivAt_id (0 : ℝ)).smul_const
      (M.R *ᵥ d.2.1 + d.2.2 • (M.Om *ᵥ e))).const_add (M.canonNext w e)) (by simp)
  have hS : HasDerivAt (fun t : ℝ => (w + t • d).2.2) d.2.2 0 := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    exact HasDerivAt.congr_deriv (((hasDerivAt_id (0 : ℝ)).mul_const d.2.2).const_add w.2.2)
      (by simp)
  have hZ : HasDerivAt (fun t : ℝ => (w + t • d).2.1) d.2.1 0 := by
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst]
    exact HasDerivAt.congr_deriv (((hasDerivAt_id (0 : ℝ)).smul_const d.2.1).const_add w.2.1)
      (by simp)
  have hXc : HasDerivAt (fun t : ℝ => (w + t • d).1) d.1 0 := by
    simp only [Prod.fst_add, Prod.smul_fst]
    exact HasDerivAt.congr_deriv (((hasDerivAt_id (0 : ℝ)).smul_const d.1).const_add w.1)
      (by simp)
  have hq : HasDerivAt (fun t : ℝ => ((hx (w + t • d), M.canonNext (w + t • d) e,
      (w + t • d).2.2) : CanonArg nx nz))
      (fderiv ℝ hx w d, M.R *ᵥ d.2.1 + d.2.2 • (M.Om *ᵥ e), d.2.2) 0 :=
    hX.prodMk (hN.prodMk hS)
  have hY' := (hyd (hx w, M.canonNext w e, w.2.2)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hq
    (by simp)
  have hY : HasDerivAt (fun t : ℝ => hy (w + t • d)) (fderiv ℝ hy w d) 0 :=
    (hyd w).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
  exact hX.prodMk (hY'.prodMk (hN.prodMk (hXc.prodMk (hY.prodMk hZ))))

/-- Differentiating (2.25) along any line: at every `w` and in every direction `d`,
`∑ₖ pₖ g_s(s_t(w, εₖ)) Ds_t(w, εₖ)d = 0`. -/
theorem ce_dir_zero {hx : CanonArg nx nz → Fin nx → ℝ} {hy : CanonArg nx nz → Fin ny → ℝ}
    {K : ℕ} {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ} (hsol : M.IsCanonSolution hx hy p e)
    (hgd : Differentiable ℝ M.g) (hxd : Differentiable ℝ hx) (hyd : Differentiable ℝ hy)
    (w d : CanonArg nx nz) :
    ∑ k, p k • fderiv ℝ M.g (M.canonComposite hx hy w (e k)) (M.ceDirDeriv hx hy (e k) w d) =
      0 := by
  have hd : HasDerivAt (fun t : ℝ => M.canonResidual hx hy p e (w + t • d))
      (∑ k, p k • fderiv ℝ M.g (M.canonComposite hx hy w (e k))
        (M.ceDirDeriv hx hy (e k) w d)) 0 := by
    unfold canonResidual
    exact HasDerivAt.fun_sum fun k _ => (((hgd _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (M.ce_hasDerivAt_line hxd hyd (e k) w d) (by simp))).const_smul (p k)
  have h0 : (fun t : ℝ => M.canonResidual hx hy p e (w + t • d)) = fun _ => 0 :=
    funext fun t => hsol _
  rw [h0] at hd
  exact hd.unique (hasDerivAt_const _ _)

/-- The averaging step of p. 102: with `h_σ = 0`, the terms of the `σ`-derivative that carry the
shock (`g_ss s_σ(ε) ·` and `h^y_{wz}Ωε`) have expectation zero. -/
theorem ce_avg_second {K : ℕ} {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ} (hp1 : ∑ k, p k = 1)
    (hp0 : ∑ k, p k • e k = 0) {Dhx : CanonArg nx nz →L[ℝ] Fin nx → ℝ}
    {Dhy : CanonArg nx nz →L[ℝ] Fin ny → ℝ} (hxs : Dhx (0, 0, 1) = 0) (hys : Dhy (0, 0, 1) = 0)
    (Dg : CanonState nx ny nz →L[ℝ] Fin (nx + ny) → ℝ)
    (D2g : CanonState nx ny nz →L[ℝ] CanonState nx ny nz →L[ℝ] Fin (nx + ny) → ℝ)
    (D2y : CanonArg nx nz →L[ℝ] CanonArg nx nz →L[ℝ] Fin ny → ℝ) (T0 : CanonState nx ny nz)
    (A : Fin nx → ℝ) (b : CanonArg nx nz) (c C : Fin ny → ℝ)
    (h0 : ∑ k, p k • D2g (M.ceSigmaDir Dhx Dhy (e k)) T0 +
      ∑ k, p k • Dg (A, D2y (Dhx (0, 0, 1), M.Om *ᵥ e k, 1) b + c, 0, 0, C, 0) = 0) :
    Dg (A, D2y (0, 0, 1) b + c, 0, 0, C, 0) = 0 := by
  have e1 : ∑ k, p k • D2g (M.ceSigmaDir Dhx Dhy (e k)) T0 = 0 := by
    have h := M.ce_sigma_dir_avg hp1 hp0 Dhx Dhy
    rw [hxs, hys, show ((0, 0, 0) : CanonArg nx nz) = 0 from rfl, map_zero, zero_add] at h
    have : ∑ k, p k • D2g (M.ceSigmaDir Dhx Dhy (e k)) T0 =
        D2g (∑ k, p k • M.ceSigmaDir Dhx Dhy (e k)) T0 := by
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply]
    rw [this, h, show ((0, 0, 0, 0, 0, 0) : CanonState nx ny nz) = 0 from rfl, map_zero]
    rfl
  let L : (Fin nz → ℝ) →ₗ[ℝ] CanonState nx ny nz :=
    { toFun := fun v => (0, D2y (0, M.Om *ᵥ v, 0) b, 0, 0, 0, 0)
      map_add' := fun a a' => by
        simp only [mulVec_add]
        rw [show ((0 : Fin nx → ℝ), M.Om *ᵥ a + M.Om *ᵥ a', (0 : ℝ)) =
          ((0 : Fin nx → ℝ), M.Om *ᵥ a, (0 : ℝ)) + (0, M.Om *ᵥ a', 0) by ext <;> simp, map_add]
        ext <;> simp
      map_smul' := fun r a => by
        simp only [mulVec_smul, RingHom.id_apply]
        rw [show ((0 : Fin nx → ℝ), r • M.Om *ᵥ a, (0 : ℝ)) =
          r • ((0 : Fin nx → ℝ), M.Om *ᵥ a, (0 : ℝ)) by ext <;> simp, map_smul]
        ext <;> simp }
  have hsplit : ∀ k, ((A, D2y (Dhx (0, 0, 1), M.Om *ᵥ e k, 1) b + c, 0, 0, C, 0) :
      CanonState nx ny nz) = (A, D2y (0, 0, 1) b + c, 0, 0, C, 0) + L (e k) := by
    intro k
    rw [hxs]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [show ((0 : Fin nx → ℝ), M.Om *ᵥ e k, (1 : ℝ)) =
      ((0 : Fin nx → ℝ), M.Om *ᵥ e k, (0 : ℝ)) + (0, 0, 1) by ext <;> simp, map_add]
    ext <;> simp
    abel
  have e2 : ∑ k, p k • Dg (A, D2y (Dhx (0, 0, 1), M.Om *ᵥ e k, 1) b + c, 0, 0, C, 0) =
      Dg (A, D2y (0, 0, 1) b + c, 0, 0, C, 0) := by
    simp only [hsplit, map_add, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hp1,
      one_smul]
    have : ∑ k, p k • Dg (L (e k)) = Dg (L (∑ k, p k • e k)) := by
      simp only [map_sum, map_smul]
    rw [this, hp0, map_zero, map_zero, add_zero]
  rw [e1, zero_add, e2] at h0
  exact h0

set_option maxHeartbeats 2000000 in
-- the proof unifies many `HasDerivAt` statements on six-fold product spaces
/-- **HM, p. 102**, the system for `h_{wσ}`: differentiating (2.31a)–(2.31b) (the derivative of
(2.25) in the direction `d = (v, u, 0)` of `(x, z)`) with respect to `σ` at the steady state,
taking expectations and using `h_σ = 0`, gives for all `v`, `u`
`g_{x'}Xd + g_{y'}(Y(h^x_w d, Ru, 0) + h^y_x Xd) + g_y Yd = 0`, where `X = h^x_{wσ}`,
`Y = h^y_{wσ}` are the `σ`-derivatives of `h^x_w`, `h^y_w` (`fderiv (fderiv h) (x̄, 0, 0) eσ`);
with `u = 0` and with `v = 0` these are the book's two displays on p. 102 (the terms with `h_σ`
and with `Ωε` vanish). Here `g`, `hˣ`, `hʸ` are `C²`. -/
theorem ce_sigma_w_system {hx : CanonArg nx nz → Fin nx → ℝ}
    {hy : CanonArg nx nz → Fin ny → ℝ} {K : ℕ} {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ}
    (hp1 : ∑ k, p k = 1) (hp0 : ∑ k, p k • e k = 0) (hsol : M.IsCanonSolution hx hy p e)
    {xb : Fin nx → ℝ} {yb : Fin ny → ℝ} (hxb : hx (xb, 0, 0) = xb) (hyb : hy (xb, 0, 0) = yb)
    (hg : ContDiff ℝ 2 M.g) (hhx : ContDiff ℝ 2 hx) (hhy : ContDiff ℝ 2 hy)
    (hxs : fderiv ℝ hx (xb, 0, 0) (0, 0, 1) = 0) (hys : fderiv ℝ hy (xb, 0, 0) (0, 0, 1) = 0)
    (v : Fin nx → ℝ) (u : Fin nz → ℝ) :
    fderiv ℝ M.g (xb, yb, 0, xb, yb, 0)
      (fderiv ℝ (fderiv ℝ hx) (xb, 0, 0) (0, 0, 1) (v, u, 0),
        fderiv ℝ (fderiv ℝ hy) (xb, 0, 0) (0, 0, 1) (fderiv ℝ hx (xb, 0, 0) (v, u, 0),
          M.R *ᵥ u, 0) +
          fderiv ℝ hy (xb, 0, 0) (fderiv ℝ (fderiv ℝ hx) (xb, 0, 0) (0, 0, 1) (v, u, 0), 0, 0),
        0, 0, fderiv ℝ (fderiv ℝ hy) (xb, 0, 0) (0, 0, 1) (v, u, 0), 0) = 0 := by
  have hgd : Differentiable ℝ M.g := hg.differentiable (by norm_num)
  have hxd : Differentiable ℝ hx := hhx.differentiable (by norm_num)
  have hyd : Differentiable ℝ hy := hhy.differentiable (by norm_num)
  have hD2g : HasFDerivAt (fderiv ℝ M.g) (fderiv ℝ (fderiv ℝ M.g) (xb, yb, 0, xb, yb, 0))
      ((xb, yb, 0, xb, yb, 0) : CanonState nx ny nz) :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _).hasFDerivAt
  have hD2x : HasFDerivAt (fderiv ℝ hx) (fderiv ℝ (fderiv ℝ hx) (xb, 0, 0))
      ((xb, 0, 0) : CanonArg nx nz) :=
    ((hhx.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _).hasFDerivAt
  have hD2y : HasFDerivAt (fderiv ℝ hy) (fderiv ℝ (fderiv ℝ hy) (xb, 0, 0))
      ((xb, 0, 0) : CanonArg nx nz) :=
    ((hhy.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _).hasFDerivAt
  have hc : HasDerivAt (fun σ : ℝ => ((xb, 0, σ) : CanonArg nx nz)) (0, 0, 1) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have hq0 : ∀ k, ((hx (xb, 0, (0 : ℝ)), M.canonNext (xb, 0, (0 : ℝ)) (e k), (0 : ℝ)) :
      CanonArg nx nz) = (xb, 0, 0) := fun k => by simp [canonNext, hxb]
  have hs0 : ∀ k, M.canonComposite hx hy (xb, 0, (0 : ℝ)) (e k) = (xb, yb, 0, xb, yb, 0) :=
    fun k => by simp [canonComposite, canonNext, hxb, hyb]
  have hq : ∀ k, HasDerivAt (fun σ : ℝ => ((hx (xb, 0, σ), M.canonNext (xb, 0, σ) (e k), σ) :
      CanonArg nx nz)) (fderiv ℝ hx (xb, 0, 0) (0, 0, 1), M.Om *ᵥ e k, 1) 0 := by
    intro k
    have hXc : HasDerivAt (fun σ : ℝ => hx (xb, 0, σ)) (fderiv ℝ hx (xb, 0, 0) (0, 0, 1)) 0 :=
      (hxd _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
    have hN : HasDerivAt (fun σ : ℝ => M.canonNext (xb, 0, σ) (e k)) (M.Om *ᵥ e k) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (M.Om *ᵥ e k)
      have h2 := HasDerivAt.fun_add (hasDerivAt_const (0 : ℝ) (M.R *ᵥ (0 : Fin nz → ℝ))) h1
      exact HasDerivAt.congr_deriv h2 (by simp)
    exact hXc.prodMk (hN.prodMk (hasDerivAt_id _))
  have hA : HasDerivAt (fun σ : ℝ => fderiv ℝ hx (xb, 0, σ) (v, u, 0))
      (fderiv ℝ (fderiv ℝ hx) (xb, 0, 0) (0, 0, 1) (v, u, 0)) 0 := by
    have := (hD2x.comp_hasDerivAt (0 : ℝ) hc).clm_apply (hasDerivAt_const (0 : ℝ)
      ((v, u, 0) : CanonArg nx nz))
    exact HasDerivAt.congr_deriv this (by simp only [map_zero, add_zero])
  have hC : HasDerivAt (fun σ : ℝ => fderiv ℝ hy (xb, 0, σ) (v, u, 0))
      (fderiv ℝ (fderiv ℝ hy) (xb, 0, 0) (0, 0, 1) (v, u, 0)) 0 := by
    have := (hD2y.comp_hasDerivAt (0 : ℝ) hc).clm_apply (hasDerivAt_const (0 : ℝ)
      ((v, u, 0) : CanonArg nx nz))
    exact HasDerivAt.congr_deriv this (by simp only [map_zero, add_zero])
  have hB : ∀ k, HasDerivAt (fun σ : ℝ => fderiv ℝ hy (hx (xb, 0, σ),
      M.canonNext (xb, 0, σ) (e k), σ) (fderiv ℝ hx (xb, 0, σ) (v, u, 0),
        M.R *ᵥ u + (0 : ℝ) • (M.Om *ᵥ e k), 0))
      (fderiv ℝ (fderiv ℝ hy) (xb, 0, 0) (fderiv ℝ hx (xb, 0, 0) (0, 0, 1), M.Om *ᵥ e k, 1)
          (fderiv ℝ hx (xb, 0, 0) (v, u, 0), M.R *ᵥ u + (0 : ℝ) • (M.Om *ᵥ e k), 0) +
        fderiv ℝ hy (xb, 0, 0) (fderiv ℝ (fderiv ℝ hx) (xb, 0, 0) (0, 0, 1) (v, u, 0), 0, 0))
      0 := by
    intro k
    have hQ := hD2y.comp_hasDerivAt_of_eq (0 : ℝ) (hq k) (hq0 k).symm
    have hU : HasDerivAt (fun σ : ℝ => ((fderiv ℝ hx (xb, 0, σ) (v, u, 0),
        M.R *ᵥ u + (0 : ℝ) • (M.Om *ᵥ e k), (0 : ℝ)) : CanonArg nx nz))
        (fderiv ℝ (fderiv ℝ hx) (xb, 0, 0) (0, 0, 1) (v, u, 0), 0, 0) 0 :=
      hA.prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))
    have := hQ.clm_apply hU
    refine HasDerivAt.congr_deriv this ?_
    simp only [Function.comp_apply, hq0]
  have hT : ∀ k, HasDerivAt (fun σ : ℝ => M.ceDirDeriv hx hy (e k) (xb, 0, σ) (v, u, 0))
      (fderiv ℝ (fderiv ℝ hx) (xb, 0, 0) (0, 0, 1) (v, u, 0),
        fderiv ℝ (fderiv ℝ hy) (xb, 0, 0) (fderiv ℝ hx (xb, 0, 0) (0, 0, 1), M.Om *ᵥ e k, 1)
          (fderiv ℝ hx (xb, 0, 0) (v, u, 0), M.R *ᵥ u + (0 : ℝ) • (M.Om *ᵥ e k), 0) +
        fderiv ℝ hy (xb, 0, 0) (fderiv ℝ (fderiv ℝ hx) (xb, 0, 0) (0, 0, 1) (v, u, 0), 0, 0),
        0, 0, fderiv ℝ (fderiv ℝ hy) (xb, 0, 0) (0, 0, 1) (v, u, 0), 0) 0 := fun k =>
    hA.prodMk ((hB k).prodMk ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      (hC.prodMk (hasDerivAt_const _ _)))))
  have hG : ∀ k, HasDerivAt (fun σ : ℝ =>
      fderiv ℝ M.g (M.canonComposite hx hy (xb, 0, σ) (e k)))
      (fderiv ℝ (fderiv ℝ M.g) (xb, yb, 0, xb, yb, 0)
        (M.ceSigmaDir (fderiv ℝ hx (xb, 0, 0)) (fderiv ℝ hy (xb, 0, 0)) (e k))) 0 := fun k =>
    hD2g.comp_hasDerivAt_of_eq (0 : ℝ) (M.ce_hasDerivAt_curve hxb (hxd _).hasFDerivAt
      (hyd _).hasFDerivAt (e k)) (hs0 k).symm
  have hPsi := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    ((hG k).clm_apply (hT k)).const_smul (p k)
  have hzero : ∀ σ : ℝ, ∑ k, p k • fderiv ℝ M.g (M.canonComposite hx hy (xb, 0, σ) (e k))
      (M.ceDirDeriv hx hy (e k) (xb, 0, σ) (v, u, 0)) = 0 := fun σ =>
    M.ce_dir_zero hsol hgd hxd hyd (xb, 0, σ) (v, u, 0)
  have h0 := hPsi.unique ((hasDerivAt_const (0 : ℝ) (0 : Fin (nx + ny) → ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun σ => by simpa only [Pi.smul_apply] using hzero σ))
  have hT0 : ∀ k, M.ceDirDeriv hx hy (e k) (xb, 0, 0) (v, u, 0) =
      (fderiv ℝ hx (xb, 0, 0) (v, u, 0),
        fderiv ℝ hy (xb, 0, 0) (fderiv ℝ hx (xb, 0, 0) (v, u, 0), M.R *ᵥ u, 0), M.R *ᵥ u, v,
        fderiv ℝ hy (xb, 0, 0) (v, u, 0), u) := fun k => by
    simp [ceDirDeriv, canonNext, hxb]
  simp only [smul_add, Finset.sum_add_distrib, hs0, hT0, zero_smul, add_zero] at h0
  exact M.ce_avg_second hp1 hp0 hxs hys _ _ _ _ _ _ _ _ h0

/-- **HM, (2.32b)**, p. 102: `h^x_{wσ} = 0`, `h^y_{wσ} = 0`. Assume `g`, `hˣ`, `hʸ` are `C²`, the
rank condition of (2.32a) (so `h_σ = 0`), and that the linear homogeneous system of
`ce_sigma_w_system` has only the trivial solution ("given that a unique solution exists").
Then the `σ`-derivatives of `h^x_w`, `h^y_w` vanish in every direction `(v, u, 0)` of `(x, z)`,
and by Young's theorem so do the `w`-derivatives of `h^x_σ`, `h^y_σ`. -/
theorem eq_2_32b {hx : CanonArg nx nz → Fin nx → ℝ} {hy : CanonArg nx nz → Fin ny → ℝ}
    {K : ℕ} {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ} (hp1 : ∑ k, p k = 1)
    (hp0 : ∑ k, p k • e k = 0) (hsol : M.IsCanonSolution hx hy p e) {xb : Fin nx → ℝ}
    {yb : Fin ny → ℝ} (hxb : hx (xb, 0, 0) = xb) (hyb : hy (xb, 0, 0) = yb)
    (hg : ContDiff ℝ 2 M.g) (hhx : ContDiff ℝ 2 hx) (hhy : ContDiff ℝ 2 hy)
    (hrank : ∀ a b, fderiv ℝ M.g (xb, yb, 0, xb, yb, 0)
      (a, fderiv ℝ hy (xb, 0, 0) (a, 0, 0) + b, 0, 0, b, 0) = 0 → a = 0 ∧ b = 0)
    (huniq : ∀ (X' : CanonArg nx nz →L[ℝ] Fin nx → ℝ) (Y' : CanonArg nx nz →L[ℝ] Fin ny → ℝ),
      (∀ v u, fderiv ℝ M.g (xb, yb, 0, xb, yb, 0) (X' (v, u, 0),
        Y' (fderiv ℝ hx (xb, 0, 0) (v, u, 0), M.R *ᵥ u, 0) +
          fderiv ℝ hy (xb, 0, 0) (X' (v, u, 0), 0, 0), 0, 0, Y' (v, u, 0), 0) = 0) →
      ∀ v u, X' (v, u, 0) = 0 ∧ Y' (v, u, 0) = 0)
    (v : Fin nx → ℝ) (u : Fin nz → ℝ) :
    fderiv ℝ (fderiv ℝ hx) (xb, 0, 0) (0, 0, 1) (v, u, 0) = 0 ∧
      fderiv ℝ (fderiv ℝ hy) (xb, 0, 0) (0, 0, 1) (v, u, 0) = 0 ∧
      fderiv ℝ (fderiv ℝ hx) (xb, 0, 0) (v, u, 0) (0, 0, 1) = 0 ∧
      fderiv ℝ (fderiv ℝ hy) (xb, 0, 0) (v, u, 0) (0, 0, 1) = 0 := by
  have hgd : Differentiable ℝ M.g := hg.differentiable (by norm_num)
  have hxd : Differentiable ℝ hx := hhx.differentiable (by norm_num)
  have hyd : Differentiable ℝ hy := hhy.differentiable (by norm_num)
  obtain ⟨hxs, hys⟩ := M.eq_2_32a hp1 hp0 hsol hxb hyb (hgd _).hasFDerivAt (hxd _).hasFDerivAt
    (hyd _).hasFDerivAt hrank
  have h := huniq _ _ (fun v u => M.ce_sigma_w_system hp1 hp0 hsol hxb hyb hg hhx hhy hxs hys v u)
    v u
  have sx := (hhx.contDiffAt : ContDiffAt ℝ 2 hx ((xb, 0, 0) : CanonArg nx nz)).isSymmSndFDerivAt
    (by simp)
  have sy := (hhy.contDiffAt : ContDiffAt ℝ 2 hy ((xb, 0, 0) : CanonArg nx nz)).isSymmSndFDerivAt
    (by simp)
  refine ⟨h.1, h.2, ?_, ?_⟩
  · rw [sx]; exact h.1
  · rw [sy]; exact h.2

omit M in
/-- **HM, (2.32c) and Appendix A.4**, pp. 102 and 113–114: the third-order systems (A.4.1)
differentiated with respect to `σ`, (A.4.2) and (A.4.3) are linear and homogeneous in
`(h^x_{wwσ}, h^y_{wwσ})` once `h_σ = 0` and `h_{wσ} = 0` are used; given uniqueness,
`h^x_{wwσ} = 0` and `h^y_{wwσ} = 0`. -/
theorem eq_2_32c_of_system {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] {X : Type*} [AddCommGroup X] [Module ℝ X] (L : V × W →ₗ[ℝ] X)
    (huniq : Function.Injective L) {hxs : V} {hys : W} (h : L (hxs, hys) = 0) :
    hxs = 0 ∧ hys = 0 := by
  have := huniq (h.trans (map_zero L).symm)
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

end CanonicalModel

end HM.PerturbationTools
