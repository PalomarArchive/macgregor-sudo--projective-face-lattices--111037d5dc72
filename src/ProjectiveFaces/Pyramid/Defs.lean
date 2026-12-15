module

public import ProjectiveFaces.CompactLines.Axioms
public import ProjectiveFaces.Faces.Support

/-!
# Two incidence conditions and pyramids: definitions

Let `K` be a compact convex set of positive dimension in a finite-dimensional real normed space,
with extreme points `M`. This file names the two incidence conditions of the pyramid proposition
and the pyramids that occur in it.

* `MidpointsInFrontier K`: (a) the midpoint of any two distinct extreme points lies in the
  relative boundary of `K`.
* `MaxFacesMeetInPoint K`: (b) two distinct maximal proper faces meet in a single point. Here a
  maximal proper face is a nonempty one (`IsLineFace`); when `K` has positive dimension the empty
  face is never maximal, so this is the paper's condition.
* `IsStrictBody B`: `B` is a compact convex set of positive dimension whose relative boundary
  consists of extreme points (a strictly convex body).
* `IsPyramid K B a`: `K` is the convex hull of `B` and a point `a` outside the affine hull of `B`.

It also proves the first step of the proof: (a), (b) and positive dimension give the three
incidence properties `LineAxioms K` used for compactness of the line faces; and the easy
converse for projective planes of faces.

Reference: D. Labardini-Fragoso, M. Neumann-Coto, M. Takane, *Cones and convex bodies with modular face lattices*, Lemmas 4–5, whose compactness argument the proof adapts.
-/

@[expose] public section

namespace ProjectiveFaces.Pyramid

open Set Module
open ProjectiveFaces.Incidence (IsFaceOf IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Condition (a): the midpoint of two distinct extreme points of `K` lies in the relative
boundary of `K`. -/
def MidpointsInFrontier (K : Set V) : Prop :=
  ∀ p ∈ K.extremePoints ℝ, ∀ q ∈ K.extremePoints ℝ, p ≠ q →
    midpoint ℝ p q ∈ intrinsicFrontier ℝ K

/-- Condition (b): two distinct maximal proper (nonempty) faces of `K` meet in a single point. -/
def MaxFacesMeetInPoint (K : Set V) : Prop :=
  ∀ L L', IsLineFace K L → IsLineFace K L' → L ≠ L' → ∃ x, L ∩ L' = {x}

/-- A strictly convex body: a compact convex set of positive dimension whose relative boundary
consists of extreme points. -/
def IsStrictBody (B : Set V) : Prop :=
  IsCompact B ∧ Convex ℝ B ∧ 1 ≤ finrank ℝ (vectorSpan ℝ B) ∧
    intrinsicFrontier ℝ B ⊆ B.extremePoints ℝ

/-- `K` is the pyramid over the base `B` with apex `a`: the apex lies outside the affine hull
of the base and `K` is the convex hull of the base and the apex. -/
def IsPyramid (K B : Set V) (a : V) : Prop :=
  a ∉ affineSpan ℝ B ∧ K = convexHull ℝ (insert a B)

variable [FiniteDimensional ℝ V] {K : Set V}

/-- A compact convex set of positive dimension has two distinct extreme points. -/
theorem exists_two_extremePoints (hKc : IsCompact K) (hKv : Convex ℝ K)
    (hN : 1 ≤ finrank ℝ (vectorSpan ℝ K)) :
    ∃ p ∈ K.extremePoints ℝ, ∃ q ∈ K.extremePoints ℝ, p ≠ q := by
  by_contra hcon
  push Not at hcon
  have hsub : K.extremePoints ℝ ⊆ {x | ∀ y ∈ K.extremePoints ℝ, y = x} :=
    fun x hx y hy => (hcon y hy x hx)
  rcases (K.extremePoints ℝ).eq_empty_or_nonempty with h0 | ⟨p, hp⟩
  · have := ProjectiveFaces.Hull.exactExt hKc hKv
    rw [h0, convexHull_empty] at this
    rw [← this, vectorSpan_empty, finrank_bot] at hN
    exact absurd hN (by norm_num)
  · have hE : K.extremePoints ℝ = {p} :=
      Set.eq_singleton_iff_unique_mem.mpr ⟨hp, fun y hy => hcon y hy p hp⟩
    have := ProjectiveFaces.Hull.exactExt hKc hKv
    rw [hE, convexHull_singleton] at this
    rw [← this, vectorSpan_singleton, finrank_bot] at hN
    exact absurd hN (by norm_num)

/-- Every relative boundary point of a compact convex set of positive dimension lies in a
nonempty maximal proper face. -/
theorem exists_lineFace_of_mem_frontier (hKc : IsCompact K) (hKv : Convex ℝ K)
    (hN : 1 ≤ finrank ℝ (vectorSpan ℝ K)) {x : V} (hx : x ∈ intrinsicFrontier ℝ K) :
    ∃ L, IsLineFace K L ∧ x ∈ L := by
  have hxK : x ∈ K := by
    have := intrinsicClosure_subset_closure (intrinsicFrontier_subset_intrinsicClosure hx)
    rwa [hKc.isClosed.closure_eq] at this
  obtain ⟨F, hFc, hF, hxF, hFK⟩ :=
    ProjectiveFaces.Faces.exists_face_of_mem_intrinsicFrontier hKv hxK hx
  obtain ⟨L, hLc, hL, hLK, hFL, hLne, hmax⟩ :=
    ProjectiveFaces.Faces.exists_nonempty_maximal_face hKc hN hF hFc hFK
  exact ⟨L, ⟨⟨hLc, hL⟩, hLne, hLK, fun G hG hLG => hmax G hG.1 hG.2 hLG⟩, hFL hxF⟩

/-- First step of the pyramid proposition: conditions (a) and (b), for a compact convex set of
positive dimension, give the incidence properties `LineAxioms K`. Two distinct extreme points
`p, q` lie in the maximal proper face containing their midpoint. -/
theorem lineAxioms_of (hKc : IsCompact K) (hKv : Convex ℝ K)
    (hN : 1 ≤ finrank ℝ (vectorSpan ℝ K)) (ha : MidpointsInFrontier K)
    (hb : MaxFacesMeetInPoint K) : LineAxioms K where
  two_points := exists_two_extremePoints hKc hKv hN
  join := by
    intro p hp q hq hpq
    obtain ⟨L, hL, hmL⟩ := exists_lineFace_of_mem_frontier hKc hKv hN (ha p hp q hq hpq)
    have hseg : midpoint ℝ p q ∈ openSegment ℝ p q := by
      rw [midpoint_eq_smul_add]
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      simp [smul_add]
    exact ⟨L, hL, (lf_isExtreme hL).left_mem_of_mem_openSegment hp.1 hq.1 hmL hseg,
      (lf_isExtreme hL).right_mem_of_mem_openSegment hp.1 hq.1 hmL hseg⟩
  meet := hb

omit [FiniteDimensional ℝ V] in
/-- Converse for projective planes of faces: they satisfy (a) and (b). -/
theorem conditions_of_planeFaces (hP : PlaneFaces K) :
    MidpointsInFrontier K ∧ MaxFacesMeetInPoint K := by
  have hA := hP.lineAxioms
  refine ⟨?_, hA.meet⟩
  intro p hp q hq hpq
  obtain ⟨L, hL, hpL, hqL⟩ := hA.join p hp q hq hpq
  exact lf_subset_intrinsicFrontier hL ((lf_convex hL).midpoint_mem hpL hqL)

end ProjectiveFaces.Pyramid
