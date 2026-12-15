module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import ProjectiveFaces.LocalSmooth.Defs
public import ProjectiveFaces.LocalSmooth.Cover
public import ProjectiveFaces.LocalSmooth.Cutoff

/-!
# Smoothness from local L² bounds on all iterated differences of the Hessian

Let `V`, `W` be finite-dimensional real inner product spaces, `Ω ⊆ V` open and `v : V → W` of class
`C²` on `Ω`. If the second derivative `D²v` satisfies local L² bounds
`∫_{B(x,r)} ‖δ_h^j D²v‖² ≤ C ‖h‖^(2j)` for every order `j ≥ 1` near every point of `Ω`
(`LocalDiffBound`), then `v` is `C^∞` on `Ω`.

The proof localizes with a smooth cutoff, and for the compactly supported function `u` so obtained
uses Plancherel's theorem: `∫ |e^{2πi⟨h,ξ⟩} - 1|^{2j} |û(ξ)|² dξ ≤ C ‖h‖^{2j}` along the coordinate
directions gives `∫ ‖ξ‖^{2j} |û(ξ)|² < ∞` for every `j`, hence `‖ξ‖^n û ∈ L¹` for every `n`, and
Fourier inversion with differentiation under the integral shows that `u` is smooth. This is the
classical characterisation of Sobolev spaces by differences and the Sobolev embedding of
`⋂ₖ Hᵏ` into `C^∞` (L. Hörmander, *The Analysis of Linear Partial Differential Operators I*,
Theorem 7.9.3 and Section 7.9; E. M. Stein, *Singular Integrals and Differentiability Properties of
Functions*, Chapter V, Section 4).
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace ProjectiveFaces.LocalSmooth

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A map into a finite-dimensional space, continuous on the open set `Ω` and satisfying
`LocalDiffBound` on `Ω`, is `C^∞` on `Ω`. -/
theorem contDiffOn_of_localDiffBound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {g : V → G} {Ω : Set V} (hΩ : IsOpen Ω) (hg : ContinuousOn g Ω)
    (hD : LocalDiffBound g Ω) : ContDiffOn ℝ ∞ g Ω := by
  have hU := uniform_of_localDiffBound hg hD
  let e : G ≃L[ℝ] (Fin (Module.finrank ℝ G) → ℝ) :=
    (Module.finBasis ℝ G).equivFun.toContinuousLinearEquiv
  have hcomp : ContDiffOn ℝ ∞ (fun y => e (g y)) Ω := by
    refine contDiffOn_pi.2 fun i => ?_
    let L : G →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ G) => ℝ) i).comp
        (e : G →L[ℝ] (Fin (Module.finrank ℝ G) → ℝ))
    exact contDiffOn_of_uniform hΩ (L.continuous.comp_continuousOn hg) (uniform_comp_clm hU L)
  have := e.symm.contDiff.comp_contDiffOn hcomp
  simpa [Function.comp_def] using this

/-- Smoothness from local L² bounds on all iterated differences of the second derivative
(last step of the L² route to Lemma 7.3 of the paper): if `v` is `C²` on the open set `Ω` and
`D²v = fderiv ℝ (fderiv ℝ v)` satisfies `LocalDiffBound` on `Ω`, then `v` is `C^∞` on `Ω`. -/
theorem smoothOfLocalDifferences {v : V → W} {Ω : Set V} (hΩ : IsOpen Ω)
    (hv : ContDiffOn ℝ 2 v Ω) (hD : LocalDiffBound (fderiv ℝ (fderiv ℝ v)) Ω) :
    ContDiffOn ℝ ∞ v Ω := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ v) Ω := hv.fderiv_of_isOpen hΩ (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ v)) Ω := h1.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have h3 := contDiffOn_of_localDiffBound hΩ h2 hD
  have h4 : ContDiffOn ℝ ∞ (fderiv ℝ v) Ω :=
    (contDiffOn_infty_iff_fderiv_of_isOpen hΩ).2 ⟨h1.differentiableOn one_ne_zero, h3⟩
  exact (contDiffOn_infty_iff_fderiv_of_isOpen hΩ).2 ⟨hv.differentiableOn (by norm_num), h4⟩

end ProjectiveFaces.LocalSmooth
