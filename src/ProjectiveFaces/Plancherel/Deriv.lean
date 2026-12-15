module

public import ProjectiveFaces.Plancherel.Basic

/-!
# Fourier integrals of first and second derivatives of compactly supported maps

For a compactly supported `C¹` map `f` from a finite-dimensional real inner product space `V`
to a complex normed space, the Fourier integral of the directional derivative `∂ᵤ f` is
`ξ ↦ 2πi ⟪u, ξ⟫ 𝓕 f ξ`; for compactly supported `C²` maps the Fourier integral of
`∂ᵤ ∂ᵥ f` is `ξ ↦ -4π² ⟪u, ξ⟫ ⟪v, ξ⟫ 𝓕 f ξ`. These are the classical formulas, e.g.
E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Chapter I,
Theorem 1.8; they are deduced here from Mathlib's `Real.fourier_fderiv`.
-/

@[expose] public section

open MeasureTheory FourierTransform
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace ProjectiveFaces.Plancherel

variable {V E W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Fourier integral of a directional derivative of a compactly supported `C¹` map. -/
theorem fourier_fderiv_apply {f : V → E} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (u ξ : V) :
    𝓕 (fun x => fderiv ℝ f x u) ξ = ((2 * Real.pi * ⟪u, ξ⟫ : ℝ) * Complex.I) • 𝓕 f ξ := by
  have hint : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hint' : Integrable (fderiv ℝ f) :=
    (hf.continuous_fderiv (by norm_num)).integrable_of_hasCompactSupport (hfc.fderiv (𝕜 := ℝ))
  rw [← Real.fourier_continuousLinearMap_apply hint', Real.fourier_fderiv hint hdiff hint']
  simp only [VectorFourier.fourierSMulRight_apply, neg_apply, neg_smul, smul_neg, neg_neg]
  rw [show ((innerSL ℝ) ξ) u = ⟪ξ, u⟫ from rfl, real_inner_comm, ← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- The Fourier integral of a second directional derivative of a compactly supported `C²` map. -/
theorem fourier_fderiv_fderiv_apply {f : V → E} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (u v ξ : V) :
    𝓕 (fun x => fderiv ℝ (fderiv ℝ f) x u v) ξ =
      ((-(4 * Real.pi ^ 2 * ⟪u, ξ⟫ * ⟪v, ξ⟫) : ℝ) : ℂ) • 𝓕 f ξ := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  set g : V → E := fun y => fderiv ℝ f y v
  have hg : ContDiff ℝ 1 g := hf1.clm_apply contDiff_const
  have hgc : HasCompactSupport g := hfc.fderiv_apply (𝕜 := ℝ) v
  have heq : (fun x => fderiv ℝ (fderiv ℝ f) x u v) = fun x => fderiv ℝ g x u := by
    funext x
    have hd : DifferentiableAt ℝ (fderiv ℝ f) x := (hf1.differentiable (by norm_num)) x
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  rw [heq, fourier_fderiv_apply hg hgc, fourier_fderiv_apply (hf.of_le (by norm_num)) hfc,
    smul_smul]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

variable [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The second derivative commutes with composition by a continuous linear map. -/
theorem fderiv_fderiv_clm_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (L : W →L[ℝ] E') {w : V → W} (hw : ContDiff ℝ 2 w) (x u v : V) :
    fderiv ℝ (fderiv ℝ (fun y => L (w y))) x u v = L (fderiv ℝ (fderiv ℝ w) x u v) := by
  have h1 : fderiv ℝ (fun y => L (w y)) = fun y => (ContinuousLinearMap.compL ℝ V W E' L)
      (fderiv ℝ w y) := by
    funext y
    exact L.fderiv_comp_left ((hw.differentiable (by norm_num)) y)
  have hd : DifferentiableAt ℝ (fderiv ℝ w) x :=
    ((hw.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  rw [h1]
  have h2 := (ContinuousLinearMap.compL ℝ V W E' L).fderiv_comp_left hd
  simp only [Function.comp_def] at h2
  rw [h2]
  rfl

end ProjectiveFaces.Plancherel
