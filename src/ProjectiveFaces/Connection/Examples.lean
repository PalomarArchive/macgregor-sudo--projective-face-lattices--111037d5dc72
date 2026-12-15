module

public import ProjectiveFaces.Connection.Span
public import ProjectiveFaces.Parallel.Examples

/-!
# Non-vacuity checks for the curvature identity and the transport step

Over the complex numbers, `f(s) = ½ J(s, s)` on `ℂ²` with values in `Herm₂(ℂ)` has constant
Hessian `J(·, ·)` of model type and vanishing third derivative, so `G = 0` satisfies
`D³f + Λ_B(G) = 0` on all of `ℂ²`. Straight lines `σ(t) = a + t x` with constant velocity are then
geodesics, and the hypotheses of `gauss`, `gauss_plane` and `stableSpan` hold together.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Connection.Examples

open ProjectiveFaces.SpinBasic ProjectiveFaces.Symbol ProjectiveFaces.Symbol.Examples
  ProjectiveFaces.Parallel ProjectiveFaces.Parallel.Examples Set
open scoped ContDiff

theorem fderiv3_quadF (s : ℂ × ℂ) : fderiv ℝ (fderiv ℝ (fderiv ℝ quadF)) s = 0 := by
  have : fderiv ℝ (fderiv ℝ quadF) = fun _ => modelB := funext fderiv2_quadF
  rw [this]
  simp

theorem par_quadF : ∀ s ∈ (univ : Set (ℂ × ℂ)), ∀ x y z : ℂ × ℂ,
    fderiv ℝ (fderiv ℝ (fderiv ℝ quadF)) s x y z +
      shearB (fderiv ℝ (fderiv ℝ quadF) s) ((fun _ => 0 : ℂ × ℂ → Herm2 ℂ →L[ℝ] ℂ × ℂ) s)
        x y z = 0 := by
  intro s _ x y z
  simp [fderiv3_quadF, shearB]

/-- The hypotheses of `gauss` are jointly satisfiable. -/
example (x y : ℂ × ℂ) := gauss isOpen_univ contDiff_quadF.contDiffOn contDiffOn_const par_quadF
  (mem_univ (0 : ℂ × ℂ)) x y

/-- The hypotheses of `gauss_plane` are jointly satisfiable. -/
example (x : ℂ × ℂ) := gauss_plane isOpen_univ contDiff_quadF.contDiffOn contDiffOn_const
  par_quadF (mem_univ (0 : ℂ × ℂ)) x (LinearEquiv.refl ℝ (ℂ × ℂ)) (LinearEquiv.refl ℝ (Herm2 ℂ))
  (fun a b => by rw [fderiv2_quadF]; rfl)

/-- The hypotheses of `stableSpan` are jointly satisfiable: a straight line is a geodesic. -/
example (a x : ℂ × ℂ) :=
  stableSpan (C := ℂ) isOpen_univ contDiff_quadF.contDiffOn
    (fun s _ => by rw [fderiv2_quadF]; exact modelB_isModelType) contDiffOn_const par_quadF
    (σ := fun t => a + t • x) (v := fun _ => x) (fun t _ => mem_univ _)
    (fun t _ => by
      have := ((hasDerivAt_id t).smul_const x).const_add a
      simpa using this.hasDerivWithinAt)
    (fun t _ => by simpa using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) x)

end ProjectiveFaces.Connection.Examples
