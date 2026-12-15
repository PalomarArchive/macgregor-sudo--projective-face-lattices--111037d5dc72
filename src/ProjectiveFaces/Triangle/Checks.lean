module

public import ProjectiveFaces.Triangle.Main
public import ProjectiveFaces.AllCentres.Checks

/-!
# Checks for Lemma 4.1

Non-vacuity: for the real model `St_3(ℝ)` in coordinates, an exposing family and a triangle
exist, so the hypotheses of `triangleCoordinates`, `deletionMaps` and `triangleEquiv` are jointly
satisfiable. Junk values: `side K e k` is `join` of two vertices and `vcoord` divides by the value
of an exposing functional at a vertex; for a triangle that value is positive (`expose_pos`), so no
junk value enters the statements. Without the triangle hypothesis (e.g. three equal points) these
definitions are junk, which is why every statement assumes `IsTriangle K e`.
-/

@[expose] public section

namespace ProjectiveFaces.Triangle.Checks

open Set
open ProjectiveFacesTargets ProjectiveFaces.ModelFaces
open ProjectiveFaces.Incidence (IsLineFace PlaneFaces)
open ProjectiveFaces.Projection (IsExposingFamily spanLift exists_exposingFamily)

/-- The hypotheses of Lemma 4.1 are jointly satisfiable, by `St_3(ℝ)`. -/
theorem hyps_satisfiable :
    ∃ (K : Set (U matDim)) (h : Set (U matDim) → (ℝ × U matDim →ₗ[ℝ] ℝ)) (e : Fin 3 → U matDim),
      IsCompact K ∧ Convex ℝ K ∧ PlaneFaces K ∧ IsExposingFamily K h ∧ IsTriangle K e := by
  have hK := modelBody_compact ProjectiveFaces.AllCentres.Checks.allowed31
  have hcv := modelBody_convex ProjectiveFaces.AllCentres.Checks.allowed31
  have hP := modelBody_plane ProjectiveFaces.AllCentres.Checks.allowed31
  obtain ⟨h, hh⟩ := exists_exposingFamily hcv
  obtain ⟨e, he⟩ := exists_triangle hK hcv hP
  exact ⟨_, h, e, hK, hcv, hP, hh, he⟩

/-- Lemma 4.1 applied to `St_3(ℝ)`: the coordinate equivalence exists, and the three side spaces
have a common positive dimension `d` with `dim K = 3d + 2`. -/
example : ∃ (K : Set (U matDim)) (h : Set (U matDim) → (ℝ × U matDim →ₗ[ℝ] ℝ))
    (e : Fin 3 → U matDim), Nonempty (spanLift K ≃ₗ[ℝ]
      (Fin 3 → ℝ) × sideSpace K h e 1 × sideSpace K h e 0 × sideSpace K h e 2) ∧
    ∃ d : ℕ, 1 ≤ d ∧ Module.finrank ℝ (vectorSpan ℝ K) = 3 * d + 2 ∧
      ∀ k, Module.finrank ℝ (sideSpace K h e k) = d := by
  obtain ⟨K, h, e, hK, hcv, hP, hh, he⟩ := hyps_satisfiable
  exact ⟨K, h, e, ⟨triangleEquiv hK hcv hP hh he⟩,
    (triangleCoordinates hK hcv hP hh he).2.2.2.2.1⟩

end ProjectiveFaces.Triangle.Checks
