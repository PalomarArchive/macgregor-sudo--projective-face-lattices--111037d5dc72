module

public import ProjectiveFaces.Spans.LineSpans

/-!
# Checks for the lifted-span statements

The distinctness hypothesis `L ≠ L'` cannot be dropped: a line face shares its whole direction
space with itself, and that space is nonzero. The lifted point `(1, p)` is never zero, so the
common line `ℝ (1, p)` is one-dimensional.
-/

@[expose] public section

namespace ProjectiveFaces.Spans.Checks

open Module
open ProjectiveFaces.Incidence (IsLineFace PlaneFaces)
open ProjectiveFaces.Homogeneous (liftPt)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

example (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K) {L : Set V}
    (hL : IsLineFace K L) : vectorSpan ℝ L ⊓ vectorSpan ℝ L ≠ ⊥ := by
  rw [inf_idem]
  intro h
  have := ProjectiveFaces.PlaneTopology.two_le_finrank_lineFace hK hcv hP hL
  rw [h, finrank_bot] at this
  omega

example (p : V) : finrank ℝ (Submodule.span ℝ {liftPt p}) = 1 :=
  finrank_span_singleton (fun h => by simpa [liftPt] using congrArg Prod.fst h)

end ProjectiveFaces.Spans.Checks
