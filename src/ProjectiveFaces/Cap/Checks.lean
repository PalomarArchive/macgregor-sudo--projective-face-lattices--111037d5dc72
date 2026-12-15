module

public import ProjectiveFaces.Cap.Main
public import ProjectiveFaces.Triangle.Checks

/-!
# Checks for Proposition 3.6

Non-vacuity: the hypotheses of `veroneseanCap` and `uniqueSecantAtPole` hold for the real model
`St_3(ℝ)` in coordinates; for `uniqueSecantAtPole` the vertex `e 0` of a triangle, the side
through `e 0` and `e 2`, its tangent span at `e 0` and the vector `(1, e 2)` satisfy every
hypothesis. Junk values: the statements use no division and no `finrank` of an
infinite-dimensional space (`V` is finite-dimensional); `PlaneFaces K` excludes the empty and
degenerate bodies.
-/

@[expose] public section

namespace ProjectiveFaces.Cap.Checks

open Set
open ProjectiveFacesTargets ProjectiveFaces.ModelFaces
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence (IsLineFace PlaneFaces)
open ProjectiveFaces.Projection
open ProjectiveFaces.Triangle

/-- The hypotheses of `uniqueSecantAtPole` are jointly satisfiable, and its conclusion gives a
point. -/
example : ∃ (K L : Set (U matDim)) (p : U matDim) (T : Submodule ℝ (ℝ × U matDim))
    (v : ℝ × U matDim), IsCompact K ∧ Convex ℝ K ∧ PlaneFaces K ∧ IsLineFace K L ∧
    p ∈ L ∩ K.extremePoints ℝ ∧ IsTangentSpan L p T ∧ v ∈ spanLift L ∧ v ∉ T := by
  obtain ⟨K, h, e, hK, hcv, hP, hh, hT⟩ := ProjectiveFaces.Triangle.Checks.hyps_satisfiable
  refine ⟨K, side K e 1, e 0, _, liftPt (e 2), hK, hcv, hP, side_isLineFace hK hcv hP hT 1,
    ⟨mem_side_of_ne hK hcv hP hT (i := 0) (k := 1) (by decide), hT.1 0⟩,
    isTangentSpan_side hK hcv hP hh hT (j := 1) (k := 0) (m := 2) (by decide) (by decide)
      (by decide),
    Submodule.subset_span ⟨e 2, mem_side_of_ne hK hcv hP hT (i := 2) (k := 1) (by decide), rfl⟩, ?_⟩
  intro hmem
  have := (Submodule.mem_inf.1 hmem).2
  rw [LinearMap.mem_ker, vcoord_self hK hcv hP hh hT] at this
  exact one_ne_zero this

/-- `veroneseanCap` applies to `St_3(ℝ)`. -/
example : ∃ K : Set (U matDim), PlaneFaces K ∧
    Submodule.span ℝ (liftPt '' K.extremePoints ℝ) = spanLift K := by
  obtain ⟨K, h, e, hK, hcv, hP, hh, hT⟩ := ProjectiveFaces.Triangle.Checks.hyps_satisfiable
  exact ⟨K, hP, (veroneseanCap hK hcv hP).1⟩

end ProjectiveFaces.Cap.Checks
