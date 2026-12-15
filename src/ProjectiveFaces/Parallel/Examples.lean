module

public import ProjectiveFaces.Parallel.Shear
public import ProjectiveFaces.Symbol.Examples

/-!
# Non-vacuity check for the unique correction

Over the complex numbers, the quadratic map `f(s) = ½ J(s, s)` on `ℂ²` with values in
`Herm₂(ℂ)` has Hessian `J(·, ·)` at every point, which has model type; so the hypotheses of
`uniqueShear` hold on all of `ℂ²` (here the correction is `0`, since `D³f = 0`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Parallel.Examples

open CompositionAlgebra ProjectiveFaces.SpinBasic ProjectiveFaces.Symbol
  ProjectiveFaces.Symbol.Examples Module
open scoped ContDiff

/-- `f(s) = ½ J(s, s)`. -/
def quadF (s : ℂ × ℂ) : Herm2 ℂ := (1 / 2 : ℝ) • modelB s s

theorem fderiv_quadF : fderiv ℝ quadF = fun s => modelB s := by
  funext s
  have h := (modelB.hasFDerivAt_of_bilinear (hasFDerivAt_id s) (hasFDerivAt_id s)).const_smul
    (1 / 2 : ℝ)
  refine h.fderiv.trans ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [modelB_apply]
  rw [Jpair_symm v s]
  module

theorem fderiv2_quadF (s : ℂ × ℂ) : fderiv ℝ (fderiv ℝ quadF) s = modelB := by
  rw [fderiv_quadF]
  exact modelB.fderiv

theorem contDiff_quadF : ContDiff ℝ ∞ quadF := by
  show ContDiff ℝ ∞ (fun s => (1 / 2 : ℝ) • modelB s s)
  have h : ContDiff ℝ ∞ (fun s : ℂ × ℂ => modelB s s) :=
    modelB.isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)
  exact h.const_smul (1 / 2 : ℝ)

/-- The hypotheses of `uniqueShear` are jointly satisfiable. -/
example := uniqueShear (C := ℂ) two_le_finrank_complex isOpen_univ contDiff_quadF.contDiffOn
  (fun s _ => by rw [fderiv2_quadF]; exact modelB_isModelType)

end ProjectiveFaces.Parallel.Examples
