module

public import ProjectiveFaces.DiscProduct.Main

/-!
# Checks for the product of two discs

Concrete members of each set named in `productDiscs`, so that none of its clauses is vacuous.
-/

@[expose] public section

namespace ProjectiveFaces.DiscProduct

open ProjectiveFacesTargets ProjectiveFaces.SupportBase

/-- The family is nonempty: `1 - x₀` belongs to it. -/
example : fam1Pt 0 ∈ supportFamily discs 0 := by
  rw [supportFamily_discs]; exact Or.inl (fam1Pt_mem 0)

/-- The torus is nonempty and its points are extreme. -/
example : torusPt (0, 0) ∈ discs.extremePoints ℝ := by
  rw [extremePoints_discs]; exact torusPt_mem _

/-- Two concrete points differing in both coordinates share no support. -/
example : ¬ SharedSupport discs 0 (torusPt (0, 0)) (torusPt (Real.pi, Real.pi)) := by
  refine no_shared_support (torusPt_mem _) (torusPt_mem _) ?_ ?_ <;>
    · intro h; simp [torusPt] at h; norm_num at h

/-- Two points differing only in the second coordinate do share a support (the first circle):
the failure of (a) needs both coordinates to differ. -/
example : SharedSupport discs 0 (torusPt (0, 0)) (torusPt (0, Real.pi)) := by
  refine ⟨fam1Pt 0, ?_, ?_, ?_⟩
  · rw [supportFamily_discs]; exact Or.inl (fam1Pt_mem 0)
  · simp [affEval_four, fam1Pt, torusPt]
  · simp [affEval_four, fam1Pt, torusPt]

end ProjectiveFaces.DiscProduct
