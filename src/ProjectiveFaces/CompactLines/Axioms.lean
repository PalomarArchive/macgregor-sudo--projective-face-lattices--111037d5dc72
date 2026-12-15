module

public import ProjectiveFaces.Incidence.Plane
public import ProjectiveFaces.Faces.Basic
public import ProjectiveFaces.Hull.Exact
public import Mathlib.Topology.Sets.VietorisTopology

/-!
# Incidence of extreme points and maximal faces

Let `K` be a compact convex set in a finite-dimensional real normed space and `M` its set of
extreme points. A *line face* is a nonempty maximal proper face of `K`.

The compactness and continuity arguments of this module use only three incidence properties,
collected in `LineAxioms K`:

* `K` has two distinct extreme points;
* two distinct extreme points lie in a common line face;
* two distinct line faces meet in a single point.

These hold when the faces of `K` form a projective plane (`PlaneFaces.lineAxioms`), and they are
also the conclusions drawn at the start of the proof of the pyramid proposition from the weaker
hypotheses (a) every midpoint of distinct extreme points is a relative boundary point, (b) distinct
maximal proper faces meet in a singleton.

This file proves the elementary consequences (unique line through two points, the meet point is
extreme, every line face is the convex hull of at least two extreme points, every relative
boundary point lies in a line face) and defines the join `join K p q`, the meet `meet L L'` and the
containing line `containingLine K x`, with junk values off their natural domains.

Reference for the argument: D. Labardini-Fragoso, M. Neumann-Coto, M. Takane, *Cones and convex bodies with modular face lattices*, Lemmas 4–5.
-/

@[expose] public section

namespace ProjectiveFaces.CompactLines

open Set TopologicalSpace Module
open ProjectiveFaces.Incidence (IsFaceOf IsLineFace PlaneFaces)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The three incidence properties used for compactness and continuity: two distinct extreme
points exist; two distinct extreme points lie in a common line face (nonempty maximal proper
face); two distinct line faces meet in exactly one point. -/
structure LineAxioms (K : Set V) : Prop where
  two_points : ∃ p ∈ K.extremePoints ℝ, ∃ q ∈ K.extremePoints ℝ, p ≠ q
  join : ∀ p ∈ K.extremePoints ℝ, ∀ q ∈ K.extremePoints ℝ, p ≠ q →
    ∃ L, IsLineFace K L ∧ p ∈ L ∧ q ∈ L
  meet : ∀ L L', IsLineFace K L → IsLineFace K L' → L ≠ L' → ∃ x, L ∩ L' = {x}

section Basic

variable {K : Set V}

theorem lf_subset {L : Set V} (h : IsLineFace K L) : L ⊆ K := h.1.2.1

theorem lf_convex {L : Set V} (h : IsLineFace K L) : Convex ℝ L := h.1.1

theorem lf_isExtreme {L : Set V} (h : IsLineFace K L) : IsExtreme ℝ K L := h.1.2

theorem lf_nonempty {L : Set V} (h : IsLineFace K L) : L.Nonempty := h.2.1

theorem lf_ne {L : Set V} (h : IsLineFace K L) : L ≠ K := h.2.2.1

theorem lf_max {L : Set V} (h : IsLineFace K L) {G : Set V} (hGc : Convex ℝ G)
    (hG : IsExtreme ℝ K G) (hLG : L ⊆ G) : G = L ∨ G = K := h.2.2.2 G ⟨hGc, hG⟩ hLG

/-- A line face is contained in the relative boundary of `K`. -/
theorem lf_subset_intrinsicFrontier {L : Set V} (h : IsLineFace K L) :
    L ⊆ intrinsicFrontier ℝ K :=
  ProjectiveFaces.Faces.face_subset_intrinsicFrontier (lf_isExtreme h) (lf_ne h)

/-- The common point of two distinct line faces is an extreme point of `K`. -/
theorem mem_extremePoints_of_inter_eq {L L' : Set V} {x : V} (h : IsLineFace K L)
    (h' : IsLineFace K L') (hx : L ∩ L' = {x}) : x ∈ K.extremePoints ℝ := by
  have : IsExtreme ℝ K (L ∩ L') := (lf_isExtreme h).inter (lf_isExtreme h')
  rw [hx] at this
  exact this.mem_extremePoints

namespace LineAxioms

variable (hA : LineAxioms K)
include hA

/-- Two line faces with two distinct common points coincide. -/
theorem eq_of_mem {L L' : Set V} (h : IsLineFace K L) (h' : IsLineFace K L') {p q : V}
    (hpq : p ≠ q) (hp : p ∈ L) (hp' : p ∈ L') (hq : q ∈ L) (hq' : q ∈ L') : L = L' := by
  by_contra hne
  obtain ⟨x, hx⟩ := hA.meet L L' h h' hne
  have h1 : p ∈ L ∩ L' := ⟨hp, hp'⟩
  have h2 : q ∈ L ∩ L' := ⟨hq, hq'⟩
  rw [hx] at h1 h2
  exact hpq (h1.trans h2.symm)

/-- Any two line faces meet. -/
theorem inter_nonempty {L L' : Set V} (h : IsLineFace K L) (h' : IsLineFace K L') :
    (L ∩ L').Nonempty := by
  by_cases hne : L = L'
  · subst hne; simpa using (lf_nonempty h)
  · obtain ⟨x, hx⟩ := hA.meet L L' h h' hne
    exact ⟨x, by rw [hx]; rfl⟩

/-- Every extreme point lies in a line face. -/
theorem exists_line_of_mem {p : V} (hp : p ∈ K.extremePoints ℝ) :
    ∃ L, IsLineFace K L ∧ p ∈ L := by
  obtain ⟨a, ha, b, hb, hab⟩ := hA.two_points
  by_cases hpa : p = a
  · subst hpa
    obtain ⟨L, hL, hpL, -⟩ := hA.join p ha b hb hab
    exact ⟨L, hL, hpL⟩
  · obtain ⟨L, hL, hpL, -⟩ := hA.join p hp a ha hpa
    exact ⟨L, hL, hpL⟩

/-- `K` is nonempty. -/
theorem nonempty : K.Nonempty := by
  obtain ⟨a, ha, -⟩ := hA.two_points
  exact ⟨a, ha.1⟩

end LineAxioms

section FiniteDimensional

variable [FiniteDimensional ℝ V]

/-- A set with two distinct points has affine dimension at least one. -/
theorem one_le_finrank_vectorSpan {S : Set V} {p q : V} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) :
    1 ≤ finrank ℝ (vectorSpan ℝ S) := by
  have hmem : p -ᵥ q ∈ vectorSpan ℝ S := vsub_mem_vectorSpan ℝ hp hq
  have hne : (⟨p -ᵥ q, hmem⟩ : vectorSpan ℝ S) ≠ 0 := by
    intro h
    apply hpq
    have := congrArg Subtype.val h
    simpa [sub_eq_zero] using this
  exact Nat.one_le_iff_ne_zero.mpr (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hne⟩).ne'

/-- Faces of a compact set are compact. -/
theorem isCompact_of_face (hK : IsCompact K) {F : Set V} (hFc : Convex ℝ F)
    (hF : IsExtreme ℝ K F) : IsCompact F :=
  hK.of_isClosed_subset (ProjectiveFaces.Faces.isClosed_face hK.isClosed hF hFc) hF.1

theorem lf_isCompact {L : Set V} (h : IsLineFace K L) (hK : IsCompact K) :
    IsCompact L := isCompact_of_face hK (lf_convex h) (lf_isExtreme h)

/-- A line face is the convex hull of the extreme points of `K` lying in it. -/
theorem lf_convexHull_eq {L : Set V} (h : IsLineFace K L) (hK : IsCompact K) :
    convexHull ℝ (L ∩ K.extremePoints ℝ) = L := by
  rw [← (lf_isExtreme h).extremePoints_eq]
  exact ProjectiveFaces.Hull.exactExt ((lf_isCompact h) hK) (lf_convex h)

/-- Some extreme point of `K` lies outside a given line face. -/
theorem lf_exists_extremePoint_not_mem {L : Set V} (h : IsLineFace K L) (hK : IsCompact K)
    (hcv : Convex ℝ K) : ∃ s ∈ K.extremePoints ℝ, s ∉ L := by
  by_contra hcon
  push Not at hcon
  apply (lf_ne h)
  refine (lf_subset h).antisymm ?_
  rw [← ProjectiveFaces.Hull.exactExt hK hcv]
  exact convexHull_min hcon (lf_convex h)

/-- The line face packaged as a nonempty compact set. -/
noncomputable def lf_toNC {L : Set V} (h : IsLineFace K L) (hK : IsCompact K) :
    NonemptyCompacts V :=
  { carrier := L, isCompact' := (lf_isCompact h) hK, nonempty' := (lf_nonempty h) }

@[simp] theorem lf_coe_toNC {L : Set V} (h : IsLineFace K L) (hK : IsCompact K) :
    (((lf_toNC h) hK : NonemptyCompacts V) : Set V) = L := rfl

namespace LineAxioms

variable (hA : LineAxioms K)
include hA

/-- `K` has affine dimension at least one. -/
theorem one_le_finrank : 1 ≤ finrank ℝ (vectorSpan ℝ K) := by
  obtain ⟨a, ha, b, hb, hab⟩ := hA.two_points
  exact one_le_finrank_vectorSpan ha.1 hb.1 hab

/-- Every line face contains two distinct extreme points of `K`. -/
theorem exists_two_of_isLineFace (hK : IsCompact K) (hcv : Convex ℝ K) {L : Set V}
    (h : IsLineFace K L) :
    ∃ p ∈ L ∩ K.extremePoints ℝ, ∃ q ∈ L ∩ K.extremePoints ℝ, p ≠ q := by
  have hne : (L ∩ K.extremePoints ℝ).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    have := (lf_convexHull_eq h) hK
    rw [h0, convexHull_empty] at this
    exact (lf_nonempty h).ne_empty this.symm
  obtain ⟨p, hp⟩ := hne
  by_contra hcon
  push Not at hcon
  have hLp : L = {p} := by
    rw [← (lf_convexHull_eq h) hK]
    have : L ∩ K.extremePoints ℝ = {p} :=
      Set.eq_singleton_iff_unique_mem.mpr ⟨hp, fun q hq => (hcon p hp q hq).symm⟩
    rw [this, convexHull_singleton]
  obtain ⟨s, hs, hsL⟩ := (lf_exists_extremePoint_not_mem h) hK hcv
  have hps : p ≠ s := fun e => hsL (e ▸ hp.1)
  obtain ⟨L', hL', hpL', hsL'⟩ := hA.join p hp.2 s hs hps
  have hsub : L ⊆ L' := by rw [hLp]; exact singleton_subset_iff.mpr hpL'
  rcases (lf_max h) (lf_convex hL') (lf_isExtreme hL') hsub with e | e
  · exact hsL (e ▸ hsL')
  · exact (lf_ne hL') e

/-- Through a point of a line face passes a second line face. -/
theorem exists_other_line (hK : IsCompact K) (hcv : Convex ℝ K) {L : Set V} (h : IsLineFace K L)
    {q : V} (hqL : q ∈ L) (hq : q ∈ K.extremePoints ℝ) :
    ∃ H, IsLineFace K H ∧ q ∈ H ∧ H ≠ L := by
  obtain ⟨s, hs, hsL⟩ := (lf_exists_extremePoint_not_mem h) hK hcv
  have hqs : q ≠ s := fun e => hsL (e ▸ hqL)
  obtain ⟨H, hH, hqH, hsH⟩ := hA.join q hq s hs hqs
  exact ⟨H, hH, hqH, fun e => hsL (e ▸ hsH)⟩

/-- Every relative boundary point of `K` lies in a line face. -/
theorem exists_line_of_mem_intrinsicFrontier (hK : IsCompact K) (hcv : Convex ℝ K) {x : V}
    (hx : x ∈ intrinsicFrontier ℝ K) : ∃ L, IsLineFace K L ∧ x ∈ L := by
  have hxK : x ∈ K := by
    have := intrinsicClosure_subset_closure (intrinsicFrontier_subset_intrinsicClosure hx)
    rwa [hK.isClosed.closure_eq] at this
  obtain ⟨F, hFc, hF, hxF, hFK⟩ :=
    ProjectiveFaces.Faces.exists_face_of_mem_intrinsicFrontier hcv hxK hx
  obtain ⟨L, hLc, hL, hLK, hFL, hLne, hmax⟩ :=
    ProjectiveFaces.Faces.exists_nonempty_maximal_face hK hA.one_le_finrank hF hFc hFK
  exact ⟨L, ⟨⟨hLc, hL⟩, hLne, hLK, fun G hG hLG => hmax G hG.1 hG.2 hLG⟩, hFL hxF⟩

end LineAxioms

end FiniteDimensional

end Basic

/-- Definition 2.2 implies the three incidence properties. -/
theorem _root_.ProjectiveFaces.Incidence.PlaneFaces.lineAxioms {K : Set V} (h : PlaneFaces K) :
    LineAxioms K := by
  obtain ⟨hfaces, hjoin, hmeet, hthree, ⟨L, L', hL, hL', hLL'⟩⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a, b, c, ha, hb, -, -, -, -, hab, -, -⟩ := hthree L hL
    exact ⟨a, ha, b, hb, hab⟩
  · intro p hp q hq hpq
    obtain ⟨L, hL, -⟩ := hjoin p hp q hq hpq
    exact ⟨L, hL⟩
  · intro L L' hL hL' hne
    obtain ⟨p, ⟨-, hpL, hpL'⟩, -⟩ := hmeet L L' hL hL' hne
    have hface : IsFaceOf K (L ∩ L') := ⟨(lf_convex hL).inter (lf_convex hL'), (lf_isExtreme hL).inter (lf_isExtreme hL')⟩
    have hneK : L ∩ L' ≠ K := fun e => (lf_ne hL) ((lf_subset hL).antisymm (e ▸ inter_subset_left))
    rcases hfaces (L ∩ L') hface ⟨p, hpL, hpL'⟩ hneK with ⟨-, x, hx⟩ | hline
    · exact ⟨x, hx⟩
    · exfalso
      rcases hline.2.2.2 L ⟨(lf_convex hL), (lf_isExtreme hL)⟩ inter_subset_left with e | e
      · -- `L = L ∩ L'`, so `L ⊆ L'`
        have hsub : L ⊆ L' := by rw [e]; exact inter_subset_right
        rcases (lf_max hL) (lf_convex hL') (lf_isExtreme hL') hsub with e' | e'
        · exact hne e'.symm
        · exact (lf_ne hL') e'
      · exact (lf_ne hL) e

end ProjectiveFaces.CompactLines
