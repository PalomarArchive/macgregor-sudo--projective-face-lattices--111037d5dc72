module

public import ProjectiveFaces.Norm.Main

/-!
# Checks for Proposition 4.3

Non-vacuity: the hypotheses of `chartComposition` and `reverseComposition` (a compact convex body
whose faces form a projective plane, an exposing family, a triangle) hold for the real model
`St₃(ℝ)` in coordinates, and the conclusions then hold at nonzero vectors. Junk values: the
statements contain no division; positive definiteness excludes the zero form; the side spaces
are nonzero (`exists_ne_zero_sideSpace`), so `quadratic_of_reverse` is applied to a nonzero `y₀`.
-/

@[expose] public section

namespace ProjectiveFaces.Norm.Checks

open Set
open ProjectiveFacesTargets ProjectiveFaces.ModelFaces
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence (IsLineFace PlaneFaces)
open ProjectiveFaces.Projection
open ProjectiveFaces.Triangle

/-- On `St₃(ℝ)` the product identity is not vacuous: the product of two nonzero side vectors is
nonzero, with positive gauge. -/
example : ∃ (K : Set (U matDim)) (h : Set (U matDim) → (ℝ × U matDim →ₗ[ℝ] ℝ))
    (e : Fin 3 → U matDim) (QX : QuadraticForm ℝ (sideSpace K h e 1))
    (QY : QuadraticForm ℝ (sideSpace K h e 0)) (QZ : QuadraticForm ℝ (sideSpace K h e 2))
    (μ : sideSpace K h e 1 →ₗ[ℝ] sideSpace K h e 0 →ₗ[ℝ] sideSpace K h e 2)
    (x : sideSpace K h e 1) (y : sideSpace K h e 0),
    IsTriangle K e ∧ QZ (μ x y) = QX x * QY y ∧ 0 < QZ (μ x y) := by
  obtain ⟨K, h, e, hK, hcv, hP, hh, hT⟩ := ProjectiveFaces.Triangle.Checks.hyps_satisfiable
  obtain ⟨QX, QY, QZ, μ, ν, hX, hY, hZ, -, -, -, -, -, -, -, -, -, -, hprod⟩ :=
    chartComposition hK hcv hP hh hT
  obtain ⟨x, hx⟩ := exists_ne_zero_sideSpace hK hcv hP hh hT 1
  obtain ⟨y, hy⟩ := exists_ne_zero_sideSpace hK hcv hP hh hT 0
  exact ⟨K, h, e, QX, QY, QZ, μ, x, y, hT, hprod x y, by
    rw [hprod]; exact mul_pos (hX x hx) (hY y hy)⟩

end ProjectiveFaces.Norm.Checks
