module

public import ProjectiveFaces.MomentCurve.Main

/-!
# Checks for the trigonometric moment curve

Concrete members of the sets named in `momentCurve`, so that none of its clauses is vacuous.
-/

@[expose] public section

namespace ProjectiveFaces.MomentCurve

open ProjectiveFacesTargets ProjectiveFaces.SupportBase Set

/-- The support through the antipodal pair `γ(0), γ(π)` belongs to the family. -/
example : Phi 0 Real.pi ∈ supportFamily curveHull 0 := by
  rw [supportFamily_curve]
  refine ⟨0, Real.pi, fun h => ?_, rfl⟩
  have := congrFun h 0
  simp [gam] at this; norm_num at this

/-- It vanishes at `γ(0)`. -/
example : affEval (Phi 0 Real.pi) (gam 0) = 0 := zeros_Phi.2 (Or.inl rfl)

/-- `γ(0)` is an extreme point. -/
example : gam 0 ∈ curveHull.extremePoints ℝ := by
  rw [extremePoints_curveHull]; exact ⟨0, rfl⟩

/-- The limit functional at `a = 0` is strictly positive at `γ(π)`: it has a single zero. -/
example : affEval (Phi 0 0) (gam Real.pi) = 8 / 3 := by
  rw [affEval_gam, trig_Phi_diag]; norm_num

/-- The limit functional is not in the family. -/
example : Phi 0 0 ∉ supportFamily curveHull 0 := Phi_diag_not_mem 0

end ProjectiveFaces.MomentCurve
