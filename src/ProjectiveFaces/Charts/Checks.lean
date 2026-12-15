module

public import ProjectiveFaces.Charts.Main
public import ProjectiveFaces.Triangle.Checks

/-!
# Checks for Proposition 4.2 and the swapped charts

Non-vacuity: the hypotheses of `bilinearChart` and `chartSwap` (compact convex body whose faces
form a projective plane, an exposing family, a triangle) hold for the real model `St_3(ℝ)` in
coordinates, and the conclusions then produce extreme points off the sides. Junk values: the
statements use no division, `q_X`, `q_Y`, `q_Z` are pinned at `0` and positive elsewhere, and the
normalizing scalar `t` is required positive, so no clause holds by a degenerate value.
-/

@[expose] public section

namespace ProjectiveFaces.Charts.Checks

open Set
open ProjectiveFacesTargets ProjectiveFaces.ModelFaces
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence (IsLineFace PlaneFaces)
open ProjectiveFaces.Projection
open ProjectiveFaces.Triangle

/-- `bilinearChart` applies to `St_3(ℝ)` and its chart at `(0, 0)` gives an extreme point off
`L₁₂` with representative `(1, e 2) + μ(0, 0) = (1, e 2)`. -/
example : ∃ (K : Set (U matDim)) (e : Fin 3 → U matDim), IsTriangle K e ∧
    ∃ p ∈ K.extremePoints ℝ, p ∉ side K e 2 := by
  obtain ⟨K, h, e, hK, hcv, hP, hh, hT⟩ := ProjectiveFaces.Triangle.Checks.hyps_satisfiable
  obtain ⟨qX, qY, μ, -, -, -, -, -, -, -, -, hex, -⟩ := bilinearChart hK hcv hP hh (h := h) hT
  obtain ⟨p, hp, hp2, -⟩ := hex 0 0
  exact ⟨K, e, hT, p, hp, hp2⟩

/-- `chartSwap` applies to `St_3(ℝ)`: both swapped charts produce points. -/
example : ∃ (K : Set (U matDim)) (e : Fin 3 → U matDim), IsTriangle K e ∧
    (∃ p ∈ K.extremePoints ℝ, p ∉ side K e 0) ∧
    (∃ σ ∈ side K e 2 ∩ K.extremePoints ℝ, σ ≠ e 0) := by
  obtain ⟨K, h, e, hK, hcv, hP, hh, hT⟩ := ProjectiveFaces.Triangle.Checks.hyps_satisfiable
  obtain ⟨⟨qX', qZ', ν, hex, -⟩, ⟨qZ, -, -, hZex, -⟩⟩ := chartSwap hK hcv hP hh (h := h) hT
  obtain ⟨p, hp, hp0, -⟩ := hex 0 0
  obtain ⟨σ, ⟨hσ, hσ0, -⟩, -⟩ := hZex 0
  exact ⟨K, e, hT, ⟨p, hp, hp0⟩, ⟨σ, hσ, hσ0⟩⟩

end ProjectiveFaces.Charts.Checks
