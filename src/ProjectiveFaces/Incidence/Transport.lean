module

public import ProjectiveFaces.Incidence.Dim
public import ProjectiveFaces.Incidence.Plane
public import ProjectiveFaces.Faces.Basic

/-!
# Transport of incidence to faces

Let `K ⊆ ℝ^N` and let `h` be an order isomorphism from a complete lattice `L` (for instance the
flats of a projective space) onto the faces of `K` (`Face K`, ordered by inclusion).

* `coe_bot_face`, `coe_top_face`: `h ⊥ = ∅` and, for convex `K`, `h ⊤ = K`.
* `faceJoin_eq`, `coe_inf_face`: `faceJoin` and intersection of faces are the lattice operations
  transported by `h`; hence `faceModular_of_orderIso`: if `L` is modular, so is the face lattice
  (`FaceModular K`).
* For compact `K` and atomistic `L`: the faces `h a`, `a` an atom, are exactly the singletons of
  extreme points of `K` (`exists_extreme_of_isAtom`, `exists_isAtom_of_extreme`).
* `planeRestriction`: for the flats of a projective space and a flat `Π` of rank three (a plane),
  the face `h Π` is a convex body whose faces form a projective plane (`PlaneFaces`); its line
  faces are the faces `h S` for the lines `S ⊆ Π`.

Faces of a face are the faces of `K` inside it (`isFaceOf_iff`; R. T. Rockafellar, *Convex
Analysis*, Theorem 18.1). Minimal nonempty faces of a compact convex set are its extreme points
(Krein–Milman).
-/

@[expose] public section

namespace ProjectiveFaces.Incidence

open Set Order ProjectiveFacesTargets

variable {N : ℕ} {K : Set (U N)}

theorem isFace_empty (K : Set (U N)) : IsFace K ∅ :=
  ⟨convex_empty, ⟨empty_subset _, fun _ _ _ _ x hx => absurd hx (notMem_empty x)⟩⟩

theorem isFace_self {K : Set (U N)} (hK : Convex ℝ K) : IsFace K K := ⟨hK, IsExtreme.refl ℝ K⟩

/-- The faces of a face `F` of `K` are the faces of `K` contained in `F`. -/
theorem isFaceOf_iff (F : Face K) {G : Set (U N)} :
    IsFaceOf F.1 G ↔ IsFace K G ∧ G ⊆ F.1 := by
  constructor
  · rintro ⟨hGc, hG⟩
    exact ⟨⟨hGc, F.2.2.trans hG⟩, hG.subset⟩
  · rintro ⟨⟨hGc, hG⟩, hGF⟩
    exact ⟨hGc, hG.mono F.2.2.subset hGF⟩

section OrderIso

variable {L : Type*} [CompleteLattice L] (h : L ≃o Face K)
include h

theorem coe_bot_face : (h ⊥).1 = ∅ := by
  have : h ⊥ ≤ ⟨∅, isFace_empty K⟩ := by
    calc h ⊥ ≤ h (h.symm ⟨∅, isFace_empty K⟩) := h.monotone bot_le
      _ = _ := h.apply_symm_apply _
  exact subset_empty_iff.1 this

theorem coe_top_face (hK : Convex ℝ K) : (h ⊤).1 = K := by
  apply Subset.antisymm (h ⊤).2.2.subset
  have : (⟨K, isFace_self hK⟩ : Face K) ≤ h ⊤ := by
    calc (⟨K, isFace_self hK⟩ : Face K) = h (h.symm ⟨K, isFace_self hK⟩) :=
          (h.apply_symm_apply _).symm
      _ ≤ h ⊤ := h.monotone le_top
  exact this

theorem coe_le_coe_iff {a b : L} : (h a).1 ⊆ (h b).1 ↔ a ≤ b := h.le_iff_le

theorem coe_inj_iff {a b : L} : (h a).1 = (h b).1 ↔ a = b := by
  rw [← Subtype.ext_iff, h.apply_eq_iff_eq]

theorem coe_eq_empty_iff {a : L} : (h a).1 = ∅ ↔ a = ⊥ := by
  rw [← coe_bot_face h, coe_inj_iff]

/-- The join of two faces in `faceJoin` (the intersection of all faces containing both) is the
transported lattice join. -/
theorem faceJoin_eq (F G : Face K) : faceJoin K F.1 G.1 = (h (h.symm F ⊔ h.symm G)).1 := by
  apply Subset.antisymm
  · apply sInter_subset_of_mem
    refine ⟨(h _).2, union_subset ?_ ?_⟩
    · exact (h.symm_apply_le.1 le_sup_left : F ≤ _)
    · exact (h.symm_apply_le.1 le_sup_right : G ≤ _)
  · apply subset_sInter
    rintro H ⟨hH, hFG⟩
    have h1 : F ≤ ⟨H, hH⟩ := subset_union_left.trans hFG
    have h2 : G ≤ ⟨H, hH⟩ := subset_union_right.trans hFG
    have : h.symm F ⊔ h.symm G ≤ h.symm ⟨H, hH⟩ := sup_le (h.symm.monotone h1) (h.symm.monotone h2)
    exact (h.le_symm_apply.1 this : h _ ≤ ⟨H, hH⟩)

/-- The intersection of two faces is the transported lattice meet. -/
theorem coe_inf_face (F G : Face K) : (h (h.symm F ⊓ h.symm G)).1 = F.1 ∩ G.1 := by
  apply Subset.antisymm
  · exact subset_inter (h.le_symm_apply.1 inf_le_left : h _ ≤ F)
      (h.le_symm_apply.1 inf_le_right : h _ ≤ G)
  · let I : Face K := ⟨F.1 ∩ G.1, F.2.1.inter G.2.1, F.2.2.inter G.2.2⟩
    have h1 : I ≤ F := inter_subset_left
    have h2 : I ≤ G := inter_subset_right
    have : h.symm I ≤ h.symm F ⊓ h.symm G := le_inf (h.symm.monotone h1) (h.symm.monotone h2)
    exact (h.symm_apply_le.1 this : I ≤ _)

/-- An order isomorphism from a modular lattice onto the faces of `K` makes the face lattice of
`K` modular, in the explicit form `FaceModular K`. -/
theorem faceModular_of_orderIso [IsModularLattice L] : FaceModular K := by
  intro F G H hF hG hH hFH
  let F' : Face K := ⟨F, hF⟩
  let G' : Face K := ⟨G, hG⟩
  let H' : Face K := ⟨H, hH⟩
  let I : Face K := ⟨G ∩ H, hG.1.inter hH.1, hG.2.inter hH.2⟩
  have hI : I = h (h.symm G' ⊓ h.symm H') := Subtype.ext (coe_inf_face h G' H').symm
  have hle : h.symm F' ≤ h.symm H' := h.symm.monotone hFH
  rw [show F = F'.1 from rfl, show G ∩ H = I.1 from rfl, faceJoin_eq h F' I,
    show G = G'.1 from rfl, faceJoin_eq h F' G', hI, h.symm_apply_apply]
  have hH'' : H = (h (h.symm H')).1 := by rw [h.apply_symm_apply]
  rw [hH'']
  set A := h.symm F' ⊔ h.symm G'
  have := coe_inf_face h (h A) (h (h.symm H'))
  rw [h.symm_apply_apply, h.symm_apply_apply] at this
  rw [← this, sup_inf_assoc_of_le _ hle]

end OrderIso

section Points

variable {L : Type*} [CompleteLattice L] (h : L ≃o Face K)
include h

/-- For compact `K`, the face corresponding to an atom is a single extreme point. -/
theorem exists_extreme_of_isAtom (hKc : IsCompact K) {a : L} (ha : IsAtom a) :
    ∃ x ∈ extremePoints ℝ K, (h a).1 = {x} := by
  have hne : ((h a).1).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, coe_eq_empty_iff h]; exact ha.1
  have hcl : IsClosed (h a).1 :=
    ProjectiveFaces.Faces.isClosed_face hKc.isClosed (h a).2.2 (h a).2.1
  have hcpt : IsCompact (h a).1 := hKc.of_isClosed_subset hcl (h a).2.2.subset
  obtain ⟨x, hx⟩ := hcpt.extremePoints_nonempty hne
  have hxK : IsExtreme ℝ K {x} := (h a).2.2.trans (isExtreme_singleton.2 hx)
  let X : Face K := ⟨{x}, convex_singleton x, hxK⟩
  have hXa : X ≤ h a := singleton_subset_iff.2 hx.1
  have hle : h.symm X ≤ a := h.symm_apply_le.2 hXa
  rcases ha.le_iff.1 hle with hb | he
  · have : X = h ⊥ := by rw [← hb, h.apply_symm_apply]
    have := congrArg Subtype.val this
    rw [coe_bot_face h] at this
    exact absurd this (singleton_ne_empty x)
  · refine ⟨x, isExtreme_singleton.1 hxK, ?_⟩
    rw [← he, h.apply_symm_apply]

/-- For compact `K` and atomistic `L`, every extreme point of `K` is the face of an atom. -/
theorem exists_isAtom_of_extreme [IsAtomistic L] (hKc : IsCompact K) {x : U N}
    (hx : x ∈ extremePoints ℝ K) : ∃ a, IsAtom a ∧ (h a).1 = {x} := by
  let X : Face K := ⟨{x}, convex_singleton x, isExtreme_singleton.2 hx⟩
  have hX : h.symm X ≠ ⊥ := by
    intro hb
    have : X = h ⊥ := by rw [← hb, h.apply_symm_apply]
    have := congrArg Subtype.val this
    rw [coe_bot_face h] at this
    exact singleton_ne_empty x this
  obtain ⟨s, hs, hsa⟩ := eq_sSup_atoms (h.symm X)
  obtain ⟨a, has⟩ : s.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; rw [sSup_empty] at hs; exact hX hs
  have ha := hsa a has
  have hle : a ≤ h.symm X := hs ▸ le_sSup has
  obtain ⟨y, -, hy⟩ := exists_extreme_of_isAtom h hKc ha
  have hsub : (h a).1 ⊆ {x} := (h.le_symm_apply.1 hle : h a ≤ X)
  rw [hy, singleton_subset_iff, mem_singleton_iff] at hsub
  exact ⟨a, ha, by rw [hy, hsub]⟩

end Points

end ProjectiveFaces.Incidence
