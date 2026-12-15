module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Real.Basic

/-!
# Bodies whose faces form a projective plane

For a set `K` in a real vector space, a face is a set `F` with `Convex ℝ F` and
`IsExtreme ℝ K F` (the empty set and `K` itself included). A *point face* is a singleton face
`{p}`, equivalently `p` is an extreme point of `K`. A *line face* is a maximal proper nonempty
face. `PlaneFaces K` says that the faces of `K` form a nondegenerate projective plane: every
nonempty proper face is a point face or a line face; two distinct extreme points lie in exactly
one line face; two distinct line faces contain exactly one common extreme point; each line face
contains at least three extreme points; and there are at least two line faces.

The points of the plane are the extreme points of `K` and the line through a line face `L` is the
set of extreme points of `K` lying in `L`.

Reference: for projective planes, F. Buekenhout (ed.), *Handbook of incidence geometry*,
North-Holland 1995, Chapter 2; for faces, R. T. Rockafellar, *Convex Analysis*, Section 18.
-/

@[expose] public section

namespace ProjectiveFaces.Incidence

open Set

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A face of `K`: a convex extreme subset (the empty set and `K` included). -/
def IsFaceOf (K F : Set V) : Prop := Convex ℝ F ∧ IsExtreme ℝ K F

/-- A point face of `K`: a face that is a singleton. -/
def IsPointFace (K F : Set V) : Prop := IsFaceOf K F ∧ ∃ p, F = {p}

/-- A line face of `K`: a nonempty proper face that is maximal among proper faces. -/
def IsLineFace (K L : Set V) : Prop :=
  IsFaceOf K L ∧ L.Nonempty ∧ L ≠ K ∧ ∀ G, IsFaceOf K G → L ⊆ G → G = L ∨ G = K

/-- Definition 2.2: the faces of `K` form a projective plane. Besides `∅` and `K`, every face is a
point face or a line face; the points are the extreme points of `K`; two distinct points lie in
exactly one line face; two distinct line faces have exactly one common point; every line face
contains at least three points; and there are at least two line faces. -/
def PlaneFaces (K : Set V) : Prop :=
  (∀ F, IsFaceOf K F → F.Nonempty → F ≠ K → IsPointFace K F ∨ IsLineFace K F) ∧
  (∀ p ∈ extremePoints ℝ K, ∀ q ∈ extremePoints ℝ K, p ≠ q →
    ∃! L, IsLineFace K L ∧ p ∈ L ∧ q ∈ L) ∧
  (∀ L L', IsLineFace K L → IsLineFace K L' → L ≠ L' →
    ∃! p, p ∈ extremePoints ℝ K ∧ p ∈ L ∧ p ∈ L') ∧
  (∀ L, IsLineFace K L → ∃ a b c, a ∈ extremePoints ℝ K ∧ b ∈ extremePoints ℝ K ∧
    c ∈ extremePoints ℝ K ∧ a ∈ L ∧ b ∈ L ∧ c ∈ L ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
  (∃ L L', IsLineFace K L ∧ IsLineFace K L' ∧ L ≠ L')

end ProjectiveFaces.Incidence
