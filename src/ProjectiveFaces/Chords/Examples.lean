module

public import ProjectiveFaces.Chords.Chords
public import ProjectiveFaces.Connection.Examples

/-!
# Non-vacuity checks for the chord lemma

Over the complex numbers, `f(s) = ½ J(s, s)` on `ℂ²` with values in `Herm₂(ℂ)` has constant
Hessian `J(·, ·)` of model type and vanishing third derivative, so `G = 0` satisfies
`D³f + Λ_B(G) = 0` on all of `ℂ²`. The hypotheses of `geodesicChords` and `chords` hold together
with `Ω = ℂ²`, and `dim_ℝ ℂ = 2`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Chords.Examples

open ProjectiveFaces.SpinBasic ProjectiveFaces.Symbol ProjectiveFaces.Symbol.Examples
  ProjectiveFaces.Parallel ProjectiveFaces.Parallel.Examples ProjectiveFaces.Connection.Examples
  Set Module
open scoped ContDiff

theorem two_le_finrank_complex : 2 ≤ finrank ℝ ℂ := by
  rw [Complex.finrank_real_complex]

/-- The hypotheses of `geodesicChords` are jointly satisfiable. -/
example := geodesicChords (C := ℂ) two_le_finrank_complex isOpen_univ
  contDiff_quadF.contDiffOn (fun s _ => by rw [fderiv2_quadF]; exact modelB_isModelType)
  contDiffOn_const par_quadF (mem_univ (0 : ℂ × ℂ))

/-- The hypotheses of `chords` are jointly satisfiable. -/
example := chords (C := ℂ) two_le_finrank_complex isOpen_univ
  contDiff_quadF.contDiffOn (fun s _ => by rw [fderiv2_quadF]; exact modelB_isModelType)
  (mem_univ (0 : ℂ × ℂ))

end ProjectiveFaces.Chords.Examples
