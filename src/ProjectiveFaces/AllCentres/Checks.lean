module

public import ProjectiveFaces.AllCentres.Main
public import ProjectiveFaces.ModelFaces.Flats

/-!
# Checks for Proposition 3.5

Non-vacuity: the hypotheses of `smoothOnAllLines` and `allCentreProjection` hold for the real
model `St_3(ℝ)` in coordinates (`ProjectiveFaces.ModelFaces.modelBody 1`), on a line face and one of
its extreme points. Junk values: no definition of this module carries a junk value; the hypotheses
`PlaneFaces K` exclude the empty set and degenerate bodies (two distinct line faces are required).
-/

@[expose] public section

namespace ProjectiveFaces.AllCentres.Checks

open Set
open ProjectiveFacesTargets ProjectiveFaces.ModelFaces
open ProjectiveFaces.Incidence (IsLineFace PlaneFaces)
open ProjectiveFaces.Regular (SmoothAt IsRegularCentre)

theorem allowed31 : Allowed 3 1 := Or.inl ⟨by norm_num, Or.inl rfl⟩

/-- The hypotheses of Proposition 3.5 are jointly satisfiable, by `St_3(ℝ)`. -/
theorem hyps_satisfiable :
    ∃ (K B : Set (U matDim)) (y : U matDim), IsCompact K ∧ Convex ℝ K ∧ PlaneFaces K ∧
      IsLineFace K B ∧ y ∈ B ∩ K.extremePoints ℝ := by
  have hP := modelBody_plane allowed31
  obtain ⟨L, -, hL, -, -⟩ := hP.2.2.2.2
  obtain ⟨a, -, -, ha, -, -, haL, -⟩ := hP.2.2.2.1 L hL
  exact ⟨_, L, a, modelBody_compact allowed31, modelBody_convex allowed31, hP, hL, haL, ha⟩

/-- Proposition 3.5 applied to `St_3(ℝ)`: there is a smooth extreme point on a line face, and the
same extreme point is a regular centre. -/
example : ∃ (K B : Set (U matDim)) (y : U matDim), IsLineFace K B ∧ SmoothAt B y ∧
    IsRegularCentre K y := by
  obtain ⟨K, B, y, hK, hcv, hP, hB, hy⟩ := hyps_satisfiable
  exact ⟨K, B, y, hB, smoothOnAllLines hK hcv hP hB hy, isRegularCentre_of_extreme hK hcv hP hy.2⟩

end ProjectiveFaces.AllCentres.Checks
