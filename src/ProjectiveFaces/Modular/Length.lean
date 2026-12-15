module

public import ProjectiveFaces.Modular.Factors
public import ProjectiveFaces.Pyramid

/-!
# Modular face lattices of length three

For a compact convex `K ⊆ ℝ^N` whose face lattice has length three (the top face has height
three), the face lattice is modular if and only if the two incidence conditions of
Proposition 2.3 hold: midpoints of distinct extreme points lie on the relative boundary, and
two distinct maximal proper faces meet in a single point (`lengthThree`). This is the remark
after Corollary 5.4 of the paper; the triangle is included as a pyramid over a segment.

Proof. If the lattice is modular, the join of two points has rank two, so it is a proper face
containing the midpoint, and two distinct coatoms (rank two) meet in an element of rank one,
a point. Conversely Proposition 2.3 (`Pyramid.midpointMeetIff`) gives a projective plane of
faces, whose lattice is modular, or a pyramid over a convex body whose relative boundary
consists of extreme points; the pyramid is the free join of its base and apex, and the face
lattice of a free join is the product of those of the factors.
-/

@[expose] public section

namespace ProjectiveFaces.Modular

set_option linter.unusedSectionVars false

open Set Module Order ProjectiveFacesTargets ProjectiveFaces.Incidence ProjectiveFaces.Pyramid
  ProjectiveFaces.Homogeneous

/-- **Length three.** For a compact convex `K ⊆ ℝ^N` whose face lattice has length three, the face
lattice is modular if and only if midpoints of distinct extreme points lie on the relative
boundary and any two distinct maximal proper faces meet in exactly one point (Proposition 2.3,
conditions (a) and (b)). -/
theorem lengthThree {N : ℕ} (K : Set (U N)) (hK : IsCompact K) (hcv : Convex ℝ K)
    (h3 : height (⟨K, hcv, IsExtreme.refl ℝ K⟩ : Face K) = 3) :
    FaceModular K ↔ MidpointsInFrontier K ∧ MaxFacesMeetInPoint K := by
  have hKf : Fact (Convex ℝ K) := ⟨hcv⟩
  have htop : (⊤ : Faces.Face K) = ⟨K, hcv, IsExtreme.refl ℝ K⟩ := Subtype.ext FreeJoin.coe_top
  have h3' : height (⊤ : Faces.Face K) = 3 := by rw [htop]; exact h3
  constructor
  · intro hmod
    have : IsModularLattice (Faces.Face K) := faceModular_iff.1 hmod
    have hfin : height (⊤ : Faces.Face K) ≠ ⊤ := by rw [h3']; exact ENat.natCast_ne_top 3
    have hh := height_ne_top' hfin
    have hr3 : rank (⊤ : Faces.Face K) = 3 := by
      have := coe_rank (hh ⊤); rw [h3'] at this; exact_mod_cast this
    refine ⟨fun p hp q hq hpq => ?_, fun L L' hL hL' hLL' => ?_⟩
    · have hP : IsAtom (FreeJoin.pointFace hp) := (FreeJoin.isAtom_iff hK).2 ⟨p, hp, rfl⟩
      have hQ : IsAtom (FreeJoin.pointFace hq) := (FreeJoin.isAtom_iff hK).2 ⟨q, hq, rfl⟩
      have hPQ : FreeJoin.pointFace hp ≠ FreeJoin.pointFace hq := fun h =>
        hpq (singleton_eq_singleton_iff.1 (congrArg Subtype.val h))
      set J := FreeJoin.pointFace hp ⊔ FreeJoin.pointFace hq with hJ
      have hr2 : rank J = 2 := rank_atom_sup_atom hP hQ hPQ (hh _)
      have hpJ : p ∈ (J : Set (U N)) :=
        FreeJoin.le_iff_subset.1 (le_sup_left : FreeJoin.pointFace hp ≤ J) rfl
      have hqJ : q ∈ (J : Set (U N)) :=
        FreeJoin.le_iff_subset.1 (le_sup_right : FreeJoin.pointFace hq ≤ J) rfl
      have hJK : (J : Set (U N)) ≠ K := by
        intro h
        have : J = ⊤ := Subtype.ext (h.trans FreeJoin.coe_top.symm)
        rw [this, hr3] at hr2; omega
      exact Faces.face_subset_intrinsicFrontier J.2.2 hJK
        (J.2.1.openSegment_subset hpJ hqJ (midpoint_mem_openSegment p q))
    · have coat : ∀ {M : Set (U N)} (hM : IsLineFace K M),
          IsCoatom (⟨M, hM.1⟩ : Faces.Face K) := fun {M} hM =>
        FreeJoin.isCoatom_iff.2 ⟨hM.2.2.1, fun H hHc hH hMH => hM.2.2.2 H ⟨hHc, hH⟩ hMH⟩
      have rk : ∀ {M : Set (U N)} (hM : IsLineFace K M), rank (⟨M, hM.1⟩ : Faces.Face K) = 2 :=
        fun {M} hM => by
          have := rank_covBy (coat hM).covBy_top (hh ⊤); omega
      have hne : (⟨L, hL.1⟩ : Faces.Face K) ≠ ⟨L', hL'.1⟩ := fun h =>
        hLL' (congrArg Subtype.val h)
      have hsup : (⟨L, hL.1⟩ : Faces.Face K) ⊔ ⟨L', hL'.1⟩ = ⊤ := by
        refine (coat hL).2 _ (lt_of_le_of_ne le_sup_left fun h => ?_)
        have hle : (⟨L', hL'.1⟩ : Faces.Face K) ≤ ⟨L, hL.1⟩ := h ▸ le_sup_right
        exact (coat hL).1 ((coat hL').2 _ (lt_of_le_of_ne hle (Ne.symm hne)))
      have hf := rankFormula (⟨L, hL.1⟩ : Faces.Face K) ⟨L', hL'.1⟩ (hh _)
      rw [hsup, hr3, rk hL, rk hL'] at hf
      have h1 : height ((⟨L, hL.1⟩ : Faces.Face K) ⊓ ⟨L', hL'.1⟩) = 1 := by
        rw [← coe_rank (hh _)]; norm_cast; omega
      obtain ⟨x, -, hx⟩ := (FreeJoin.isAtom_iff hK).1 (isAtom_of_height_eq_one h1)
      exact ⟨x, by rw [← hx, FreeJoin.coe_inf]⟩
  · rintro ⟨ha, hb⟩
    have hN : 1 ≤ finrank ℝ (vectorSpan ℝ K) := by
      have : height (⊤ : Faces.Face K) ≤ (finrank ℝ (vectorSpan ℝ K) + 1 : ℕ) :=
        height_le_iff.2 fun p _ => by exact_mod_cast Faces.finiteFaceLength_ltSeries p
      rw [h3'] at this
      have : (3 : ℕ) ≤ finrank ℝ (vectorSpan ℝ K) + 1 := by exact_mod_cast this
      omega
    rcases (midpointMeetIff hK hcv hN).1 ⟨ha, hb⟩ with hpl | ⟨B, a, hB, hP⟩
    · obtain ⟨P, ℒ, hP, -, ⟨h⟩⟩ := (thickRank_iff_flats hK hcv).1 hpl
      exact Incidence.faceModular hP h
    · let F : Fin 2 → Set (U N) := ![B, {a}]
      have hFc : ∀ i, Convex ℝ (F i) := Fin.forall_fin_two.2 ⟨hB.2.1, convex_singleton a⟩
      have : ∀ i, Fact (Convex ℝ (F i)) := fun i => ⟨hFc i⟩
      have hhull : K = convexHull ℝ (⋃ i, F i) := by
        rw [hP.2]; congr 1; ext x
        simp [F, Fin.exists_fin_two, or_comm]
      have hind : iSupIndep fun i => Submodule.span ℝ (liftPt '' F i) := by
        refine (iSupIndep_pair (i := 0) (j := 1) (by decide)
          (fun k => by fin_cases k <;> simp)).2 ?_
        show Disjoint (Submodule.span ℝ (liftPt '' B)) (Submodule.span ℝ (liftPt '' {a}))
        rw [image_singleton]
        exact Submodule.disjoint_span_singleton.2 fun h =>
          absurd (mem_affineSpan_of_liftPt_mem_span h) hP.1
      refine faceModular_iff.2 ((FreeJoin.freeJoin_modular_iff hFc hhull hind).2 ?_)
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · have : Fact (Convex ℝ B) := ⟨hB.2.1⟩
        exact modular_strict (S := B) hB.2.2.2
      · have : Fact (Convex ℝ ({a} : Set (U N))) := ⟨convex_singleton a⟩
        exact modular_singleton (S := ({a} : Set (U N))) rfl

end ProjectiveFaces.Modular
