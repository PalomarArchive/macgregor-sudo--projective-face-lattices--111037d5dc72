module

public import ProjectiveFaces.CompactLines.Compact

/-!
# The relative boundary in a projective plane of faces

When the faces of a compact convex set `K` form a projective plane (`PlaneFaces K`):

* the relative boundary of `K` is the union of the line faces;
* each line face `L` is a compact convex set of affine dimension at least one; its extreme points
  are the extreme points of `K` lying on `L`, and its relative boundary is exactly this set;
* two distinct line faces meet in exactly one extreme point of `K`.

The equality of the relative boundary of `L` with its extreme points comes from the face lattice:
a proper face of `L` is a face of `K` strictly inside a maximal proper face, so a point. Under the
weaker hypotheses of the pyramid proposition this step instead needs an open midpoint argument.
-/

@[expose] public section

namespace ProjectiveFaces.CompactLines

open Set Module
open ProjectiveFaces.Incidence (IsFaceOf IsLineFace PlaneFaces)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

/-- Under `LineAxioms`, the relative boundary of `K` is the union of its line faces. -/
theorem intrinsicFrontier_eq_sUnion (hK : IsCompact K) (hcv : Convex ℝ K) (hA : LineAxioms K) :
    intrinsicFrontier ℝ K = ⋃₀ {L | IsLineFace K L} := by
  ext x
  constructor
  · intro hx
    obtain ⟨L, hL, hxL⟩ := hA.exists_line_of_mem_intrinsicFrontier hK hcv hx
    exact ⟨L, hL, hxL⟩
  · rintro ⟨L, hL, hxL⟩
    exact lf_subset_intrinsicFrontier hL hxL

/-- In a projective plane of faces, the relative boundary of a line face is exactly its set of
extreme points. -/
theorem intrinsicFrontier_lineFace (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
    {L : Set V} (hL : IsLineFace K L) : intrinsicFrontier ℝ L = L.extremePoints ℝ := by
  have hA := hP.lineAxioms
  obtain ⟨p, hp, q, hq, hpq⟩ := hA.exists_two_of_isLineFace hK hcv hL
  apply subset_antisymm
  · intro x hx
    have hxL : x ∈ L := by
      have := intrinsicClosure_subset_closure (intrinsicFrontier_subset_intrinsicClosure hx)
      rwa [(lf_isCompact hL hK).isClosed.closure_eq] at this
    obtain ⟨F, hFc, hF, hxF, hFL⟩ :=
      ProjectiveFaces.Faces.exists_face_of_mem_intrinsicFrontier (lf_convex hL) hxL hx
    have hFK : IsExtreme ℝ K F := ProjectiveFaces.Faces.face_trans (lf_isExtreme hL) hF
    have hFsubL : F ⊆ L := hF.1
    have hFneK : F ≠ K := fun e => lf_ne hL ((lf_subset hL).antisymm (e ▸ hFsubL))
    rcases hP.1 F ⟨hFc, hFK⟩ ⟨x, hxF⟩ hFneK with ⟨-, y, hy⟩ | hline
    · subst hy
      rw [mem_singleton_iff.mp hxF]
      exact hF.mem_extremePoints
    · exfalso
      rcases hline.2.2.2 L ⟨lf_convex hL, lf_isExtreme hL⟩ hFsubL with e | e
      · exact hFL e.symm
      · exact lf_ne hL e
  · intro x hx
    have hsingle : IsExtreme ℝ L {x} := isExtreme_singleton.mpr hx
    have hne : ({x} : Set V) ≠ L := by
      intro e
      have h1 : p ∈ ({x} : Set V) := e ▸ hp.1
      have h2 : q ∈ ({x} : Set V) := e ▸ hq.1
      exact hpq ((mem_singleton_iff.mp h1).trans (mem_singleton_iff.mp h2).symm)
    exact ProjectiveFaces.Faces.face_subset_intrinsicFrontier hsingle hne (mem_singleton x)

/-- **Line faces in a projective plane of faces.** If the faces of the compact convex set `K` form
a projective plane, then the relative boundary of `K` is the union of the line faces; each line
face `L` is compact, convex, of affine dimension at least one, its extreme points are the extreme
points of `K` on `L`, and its relative boundary equals its set of extreme points; and two distinct
line faces meet in exactly one extreme point of `K`. -/
theorem strictLines (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K) :
    intrinsicFrontier ℝ K = ⋃₀ {L | IsLineFace K L} ∧
    (∀ L, IsLineFace K L → IsCompact L ∧ Convex ℝ L ∧ 1 ≤ finrank ℝ (vectorSpan ℝ L) ∧
      L.extremePoints ℝ = L ∩ K.extremePoints ℝ ∧ intrinsicFrontier ℝ L = L.extremePoints ℝ) ∧
    (∀ L L', IsLineFace K L → IsLineFace K L' → L ≠ L' →
      ∃ p ∈ K.extremePoints ℝ, L ∩ L' = {p}) := by
  have hA := hP.lineAxioms
  refine ⟨intrinsicFrontier_eq_sUnion hK hcv hA, fun L hL => ?_, fun L L' hL hL' hne => ?_⟩
  · obtain ⟨p, hp, q, hq, hpq⟩ := hA.exists_two_of_isLineFace hK hcv hL
    exact ⟨lf_isCompact hL hK, lf_convex hL, one_le_finrank_vectorSpan hp.1 hq.1 hpq,
      (lf_isExtreme hL).extremePoints_eq, intrinsicFrontier_lineFace hK hcv hP hL⟩
  · obtain ⟨h1, h2⟩ := meet_spec hA hL hL' hne
    exact ⟨_, h2, h1⟩

end ProjectiveFaces.CompactLines
