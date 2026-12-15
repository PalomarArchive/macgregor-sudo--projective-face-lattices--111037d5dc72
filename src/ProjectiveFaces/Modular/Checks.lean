module

public import ProjectiveFaces.Modular.Main
public import ProjectiveFaces.Incidence.Checks

/-!
# Checks for the modular face lattice results

Non-vacuity witnesses for the hypotheses of the main statements and checks of degenerate
cases.
-/

@[expose] public section

namespace ProjectiveFaces.Modular.Checks

open Set Order ProjectiveFacesTargets ProjectiveFaces.Incidence ProjectiveFaces.Incidence.Checks

/-- `projective_of_irreducible` applies to the flats of the Fano plane (height three, any two
points related): the reconstructed geometry is a projective plane whose flats are the Fano
flats. -/
example : IsProjectiveSpace (atomLines (Flat fano)) ∧ HasProjDim (atomLines (Flat fano)) 2 ∧
    Nonempty (Flat (atomLines (Flat fano)) ≃o Flat fano) := by
  have := isModularLattice fano_isProjectiveSpace
  refine projective_of_irreducible ?_ fun a b ha hb => atomRel_flats fano_isProjectiveSpace ha hb
  exact (hasProjDim_iff_height.1 fano_hasProjDim)

/-- The same for a single line with three points (height two, projective dimension one). -/
example : IsProjectiveSpace (atomLines (Flat line3)) ∧ HasProjDim (atomLines (Flat line3)) 1 := by
  have := isModularLattice line3_isProjectiveSpace
  obtain ⟨h1, h2, -⟩ := projective_of_irreducible (hasProjDim_iff_height.1 line3_hasProjDim)
    fun a b ha hb => atomRel_flats line3_isProjectiveSpace ha hb
  exact ⟨h1, h2⟩

/-- The hypotheses on `K` in Theorem B are jointly satisfiable (a point of `ℝ¹`). -/
example : ({0} : Set (U 1)).Nonempty ∧ IsCompact ({0} : Set (U 1)) ∧
    Convex ℝ ({0} : Set (U 1)) :=
  ⟨singleton_nonempty _, isCompact_singleton, convex_singleton _⟩

/-- A point is a free join of one factor of the first kind, and its face lattice is modular
(the converse direction needs no model hypothesis here: no model factor occurs). -/
example : FactorKind ({0} : Set (U 1)) := Or.inl ⟨0, rfl⟩

example : FaceModular ({0} : Set (U 1)) := by
  have : Fact (Convex ℝ ({0} : Set (U 1))) := ⟨convex_singleton _⟩
  exact faceModular_iff.2 (modular_singleton rfl)

/-- `nonempty_faceIso`: the identity is an affine isomorphism of any set with itself. -/
example {N : ℕ} (K : Set (U N)) : Nonempty (FaceSet K ≃o FaceSet K) :=
  nonempty_faceIso ⟨AffineMap.id ℝ (U N), AffineMap.id ℝ (U N), fun _ hx => hx, fun _ hx => hx,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Junk check: the empty set has a modular face lattice (only one face), while it is excluded
from Theorem B by `K.Nonempty`. -/
example : FaceModular (∅ : Set (U 1)) := by
  intro F G H hF hG hH _
  have hF' : F = ∅ := subset_empty_iff.1 hF.2.1
  have hH' : H = ∅ := subset_empty_iff.1 hH.2.1
  subst hF' hH'
  simp only [inter_empty]
  exact subset_empty_iff.1 (sInter_subset_of_mem ⟨hF, by simp⟩)

/-- Junk check: a lattice of height one (the face lattice of a point) is covered by
`isModularLattice_of_cases`; `Bool` is such a lattice. -/
example : IsModularLattice Bool :=
  isModularLattice_of_cases fun x => by cases x <;> simp

end ProjectiveFaces.Modular.Checks
