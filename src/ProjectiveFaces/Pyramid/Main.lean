module

public import ProjectiveFaces.Pyramid.Converse

/-!
# Two incidence conditions and pyramids (the pyramid proposition)

Let `K` be a compact convex set of positive dimension `N` in a finite-dimensional real normed
space, with extreme points `M`. Suppose

* (a) every midpoint of two distinct points of `M` lies in the relative boundary of `K`, and
* (b) two distinct maximal proper faces of `K` meet in a single point.

Then the faces of `K` form a projective plane, or `K` is a pyramid over a compact convex body of
positive dimension whose relative boundary consists of extreme points (a strictly convex body).
Conversely both kinds of body satisfy (a) and (b). This is `midpointMeetIff`. The triangle is the
pyramid over a segment (`ProjectiveFaces.Pyramid.Checks.triangle_isPyramid`).

The proof (`lineAxioms_of`, `lineFace_frontier_subset`, `thickOrApex_of_lineAxioms`) adapts the
compactness argument of D. Labardini-Fragoso, M. Neumann-Coto and M. Takane, *Cones and convex bodies with modular face lattices*, Lemmas 4–5, and uses Brouwer's invariance of domain on the boundary
sphere for the strictness of the maximal faces.

Main statements:

* `midpointMeetIff`: (a) ∧ (b) ↔ projective plane of faces ∨ pyramid over a strictly convex body.
* `lineFace_strict`: under (a) and (b) every maximal proper face is a strictly convex body whose
  relative boundary consists of extreme points of `K`.
* `thickOrApex`: under (a) and (b), every maximal proper face has at least three extreme points,
  or `K` is a pyramid over a maximal proper face with an extreme apex.
* `conditions_of_planeFaces`, `conditions_of_pyramid`: the converse.
-/

@[expose] public section

open Set Module

namespace ProjectiveFaces.Pyramid

open ProjectiveFaces.Incidence (IsFaceOf IsPointFace IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Under `LineAxioms`, condition (a) holds: the midpoint of two distinct extreme points lies in
the maximal proper face through them, hence in the relative boundary. -/
theorem midpoints_of_lineAxioms {K : Set V} (hA : LineAxioms K) :
    MidpointsInFrontier K := by
  intro p hp q hq hpq
  obtain ⟨L, hL, hpL, hqL⟩ := hA.join p hp q hq hpq
  exact lf_subset_intrinsicFrontier hL ((lf_convex hL).midpoint_mem hpL hqL)

variable [FiniteDimensional ℝ V] {K : Set V}

/-- For a compact convex set of positive dimension, (a) and (b) together are equivalent to the
three incidence properties `LineAxioms K`. -/
theorem conditions_iff_lineAxioms (hKc : IsCompact K) (hKv : Convex ℝ K)
    (hN : 1 ≤ finrank ℝ (vectorSpan ℝ K)) :
    (MidpointsInFrontier K ∧ MaxFacesMeetInPoint K) ↔ LineAxioms K :=
  ⟨fun h => lineAxioms_of hKc hKv hN h.1 h.2, fun hA => ⟨midpoints_of_lineAxioms hA, hA.meet⟩⟩

/-- **Strictness of the maximal faces** (pyramid proposition, first part of the proof). Under (a)
and (b), for a compact convex set of positive dimension, every nonempty maximal proper face `L` is
a strictly convex body, and its relative boundary consists of extreme points of `K`. -/
theorem lineFace_strict (hKc : IsCompact K) (hKv : Convex ℝ K)
    (hN : 1 ≤ finrank ℝ (vectorSpan ℝ K)) (ha : MidpointsInFrontier K)
    (hb : MaxFacesMeetInPoint K) {L : Set V} (hL : IsLineFace K L) :
    IsStrictBody L ∧ intrinsicFrontier ℝ L ⊆ K.extremePoints ℝ := by
  have hA := lineAxioms_of hKc hKv hN ha hb
  exact ⟨lineFace_isStrictBody hKc hKv hA hL, lineFace_frontier_subset hKc hKv hA hL⟩

/-- **Thick lines or an apex.** Under (a) and (b), for a compact convex set of positive dimension,
either every nonempty maximal proper face contains three distinct extreme points, or `K` is the
pyramid over a maximal proper face `B`, a strictly convex body, with an extreme apex `a`. -/
theorem thickOrApex (hKc : IsCompact K) (hKv : Convex ℝ K)
    (hN : 1 ≤ finrank ℝ (vectorSpan ℝ K)) (ha : MidpointsInFrontier K)
    (hb : MaxFacesMeetInPoint K) :
    (∀ L, IsLineFace K L → ThreePoints K L) ∨
      ∃ B a, IsLineFace K B ∧ a ∈ K.extremePoints ℝ ∧ IsStrictBody B ∧ IsPyramid K B a :=
  thickOrApex_of_lineAxioms hKc hKv (lineAxioms_of hKc hKv hN ha hb)

/-- **The pyramid proposition.** Let `K` be a compact convex set of positive dimension. Every
midpoint of two distinct extreme points lies in the relative boundary of `K` and two distinct
maximal proper faces meet in a single point if and only if the faces of `K` form a projective
plane or `K` is a pyramid over a strictly convex body (compact, convex, of positive dimension,
with relative boundary consisting of extreme points). -/
theorem midpointMeetIff (hKc : IsCompact K) (hKv : Convex ℝ K)
    (hN : 1 ≤ finrank ℝ (vectorSpan ℝ K)) :
    (MidpointsInFrontier K ∧ MaxFacesMeetInPoint K) ↔
      PlaneFaces K ∨ ∃ B a, IsStrictBody B ∧ IsPyramid K B a := by
  constructor
  · rintro ⟨ha, hb⟩
    have hA := lineAxioms_of hKc hKv hN ha hb
    rcases thickOrApex_of_lineAxioms hKc hKv hA with h | ⟨B, a, -, -, hB, hP⟩
    · exact Or.inl (planeFaces_of_thick hKc hKv hA h)
    · exact Or.inr ⟨B, a, hB, hP⟩
  · rintro (hP | ⟨B, a, hB, hP⟩)
    · exact conditions_of_planeFaces hP
    · exact conditions_of_pyramid hB hP

end ProjectiveFaces.Pyramid
