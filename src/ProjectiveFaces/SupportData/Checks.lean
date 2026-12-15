module

public import ProjectiveFaces.SupportData.Open

/-!
# Checks for supports at a point

Degenerate values of the predicates of this module.
-/

@[expose] public section

namespace ProjectiveFaces.SupportData.Checks

open Set ProjectiveFacesTargets ProjectiveFaces.SupportBase ProjectiveFaces.SupportData

/-- The zero function is critical everywhere (the annihilator is a vector space). -/
example (N : ℕ) (M : Set (U N)) (q : U N) : Crit M q 0 :=
  ⟨by simp [affEval], fun _ _ _ _ _ _ _ _ => by simp [linEval]⟩

/-- Junk value: the empty body has no exposed points. -/
example (N : ℕ) (c : U N) : exposedSet (∅ : Set (U N)) c = ∅ := by
  ext p; simp [exposedSet]

/-- Junk value: with no local graph at `p` the positive Hessian condition holds vacuously, so
`PosHessAt` is only meaningful together with an embedding hypothesis. -/
example (N : ℕ) (p : U N) (e : ℝ × U N) : PosHessAt (∅ : Set (U N)) p e := by
  intro m b A Ω f W hg
  have := (ProjectiveFaces.Graph.IsGraphAt.param_mem hg hg.2.1).1
  exact this.elim

/-- The squared Euclidean norm vanishes only at zero, and is positive at a unit vector. -/
example : 0 < sqn (Pi.single 0 1 : U 1) := by simp [sqn]

end ProjectiveFaces.SupportData.Checks
