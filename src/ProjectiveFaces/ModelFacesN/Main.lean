module

public import ProjectiveFaces.ModelFacesN.Faces
public import ProjectiveFaces.ModelFacesN.Lattice
public import ProjectiveFaces.Herm
public import ProjectiveFaces.Spectral
public import ProjectiveFaces.Modular.Factors
public import ProjectiveFaces.ModelFaces.Flats

/-!
# The face lattices of the models `Sₙ(D)` of every order

For `D = ℝ, ℂ, ℍ` (`d = 1, 2, 4`) and every `n ≥ 1`, the faces of `St n d` correspond to the
subspaces of `Dⁿ` (`faceIsoSt`): the matrix bridge `matMap` identifies `St n d` affinely with the
trace-one positive matrices over `D` (`affIso_stA`), whose faces are the states supported on a
subspace (`ProjectiveFaces.ModelFacesN.faceIsoA`, `mem_faceOf`). Since the subspaces of `Dⁿ`
form a projective geometry of dimension `n - 1` (`subspaceProjective`), the model, put in
coordinates `ℝ^N` (`bodyN`), is a nonempty compact convex body whose face lattice is the lattice
of flats of a projective space of dimension `n - 1` with at least three points on each line
(`modelFlatsN`), and is modular (`modelModularN`). With the octonionic plane of order three
(`ProjectiveFaces.ModelFaces.modelFlats`) this covers every allowed model (`modelFlatsAll`).
`modelHyp4` and `modelHyp3` are, the model hypotheses `hModel4` and `hModel` of
`ProjectiveFaces.Modular` (Theorem B).

References: E. M. Alfsen and F. W. Shultz, *State spaces of operator algebras*, Birkhäuser 2001,
Chapter 4; G. Birkhoff, *Lattice Theory*, revised edition, 1948, Chapter VIII; the paper's remark
after Definition 2.6.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.ModelFacesN

open Matrix ProjectiveFacesTargets ProjectiveFaces.Assoc ProjectiveFaces.Herm
  ProjectiveFaces.Spectral ProjectiveFaces.Modular

set_option linter.unusedSectionVars false

variable {D : Type} [NormedDivisionRing D] [NormedAlgebra ℝ D] [StarRing D] [AssocScalar D]
  [FiniteDimensional ℝ D] {n d : ℕ}

/-- The matrix bridge identifies `St n d` affinely with the trace-one positive matrices over `D`
(for `d ≠ 8`). -/
theorem affIso_stA (f : MatEmb D d) (hd : d ≠ 8) : AffIsoOn (stA n D) (St n d) := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (matMap (n := n) f)
    (LinearMap.ker_eq_bot.2 (matMap_injective f))
  have hgf : ∀ A, g (matMap f A) = A := fun A => congrArg (fun φ => φ A) hg
  refine ⟨(matMap (n := n) f).toAffineMap, g.toAffineMap, ?_, ?_, ?_, ?_⟩
  · intro A hA
    exact (matMap_mem_St_iff f hd A).2 hA
  · intro y hy
    obtain ⟨A, rfl⟩ := exists_matMap f hy.1.1.1
    simp only [LinearMap.coe_toAffineMap]
    rw [hgf]
    exact (matMap_mem_St_iff f hd A).1 hy
  · intro A _
    simp only [LinearMap.coe_toAffineMap]
    exact hgf A
  · intro y hy
    obtain ⟨A, rfl⟩ := exists_matMap f hy.1.1.1
    simp only [LinearMap.coe_toAffineMap]
    rw [hgf]

/-- **The faces of `St n d` are the subspaces of `Dⁿ`** (`d = 1, 2, 4`, any `n`): an order
isomorphism from the subspace lattice of `Dⁿ` onto the faces of `St n d` ordered by inclusion.
The face of a subspace `W` is the image under `matMap` of the states all of whose rows lie in
`W` (`mem_faceOf`). -/
theorem faceIsoSt (f : MatEmb D d) (hd : d ≠ 8) :
    Nonempty (Submodule D (Fin n → D) ≃o
      {F : Set (Mat n) // Convex ℝ F ∧ IsExtreme ℝ (St n d) F}) := by
  obtain ⟨e⟩ := nonempty_faceIso (affIso_stA (n := n) f hd)
  exact ⟨faceIsoA.trans e⟩

/-- Coordinates on `Mat n`. -/
def coordN (n : ℕ) : Mat n ≃ₗ[ℝ] U (Module.finrank ℝ (Mat n)) :=
  (Module.finBasis ℝ (Mat n)).equivFun

/-- The model `St n d` in coordinates `ℝ^N`. -/
def bodyN (n d : ℕ) : Set (U (Module.finrank ℝ (Mat n))) := coordN n '' St n d

theorem bodyN_affIso (n d : ℕ) : AffIsoOn (bodyN n d) (St n d) := by
  refine ⟨(coordN n).symm.toLinearMap.toAffineMap, (coordN n).toLinearMap.toAffineMap,
    ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; simpa using hx
  · intro x hx; exact ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩; simp
  · intro y _; simp

theorem bodyN_nonempty (h : Allowed n d) : (bodyN n d).Nonempty := by
  have hn : 0 < n := by rcases h with ⟨h1, -⟩ | ⟨rfl, -⟩ <;> omega
  exact ⟨_, _, (allowedPackage h).idem_subset_st
    ((diagFrame (ProjectiveFaces.Minors.one_le_of_allowed h)).1 ⟨0, hn⟩), rfl⟩

theorem bodyN_compact (h : Allowed n d) : IsCompact (bodyN n d) :=
  (allowedPackage h).isCompact_st.image
    (LinearMap.continuous_of_finiteDimensional (coordN n).toLinearMap)

theorem bodyN_convex (h : Allowed n d) : Convex ℝ (bodyN n d) :=
  (allowedPackage h).convex_st.linear_image (coordN n).toLinearMap

/-- The faces of `bodyN n d` as a lattice of flats, given a matrix bridge (`d ≠ 8`). -/
theorem flats_of_emb (f : MatEmb D d) (hd : d ≠ 8) (hn : 1 ≤ n) :
    ∃ (P : Type) (ℒ : Set (Set P)), IsProjectiveSpace ℒ ∧ HasProjDim ℒ (n - 1) ∧
      Nonempty (Flat ℒ ≃o Face (bodyN n d)) := by
  obtain ⟨P, ℒ, hP, hdim, ⟨e⟩⟩ := subspaceProjective (D := D) hn
  obtain ⟨e1⟩ := faceIsoSt (n := n) f hd
  obtain ⟨e2⟩ := nonempty_faceIso (bodyN_affIso n d)
  exact ⟨P, ℒ, hP, hdim, ⟨((e.trans e1).trans e2.symm : Flat ℒ ≃o FaceSet (bodyN n d))⟩⟩

theorem flats_assoc (h : Allowed n d) (hd : d ≠ 8) :
    ∃ (P : Type) (ℒ : Set (Set P)), IsProjectiveSpace ℒ ∧ HasProjDim ℒ (n - 1) ∧
      Nonempty (Flat ℒ ≃o Face (bodyN n d)) := by
  rcases h with ⟨hn, rfl | rfl | rfl⟩ | ⟨-, rfl⟩
  · exact flats_of_emb matReal (by norm_num) hn
  · exact flats_of_emb matComplex (by norm_num) hn
  · exact flats_of_emb matQuat (by norm_num) hn
  · exact absurd rfl hd

/-- **Theorem A's hypotheses for the models of every order** (`d = 1, 2, 4`, `n ≥ 1`): `St n d`
in coordinates is a nonempty compact convex body affinely isomorphic to `St n d` whose face
lattice is order-isomorphic to the flats of a projective space of dimension `n - 1` (every line
having at least three points). For `n ≥ 3` these are the hypotheses of
`ProjectiveFacesTargets.projectiveFaces` with `r = n - 1 ≥ 2`. -/
theorem modelFlatsN (h : Allowed n d) (hd : d ≠ 8) :
    ∃ (M : ℕ) (L : Set (U M)), L.Nonempty ∧ IsCompact L ∧ Convex ℝ L ∧ AffIsoOn L (St n d) ∧
      ∃ (P : Type) (ℒ : Set (Set P)), IsProjectiveSpace ℒ ∧ HasProjDim ℒ (n - 1) ∧
        Nonempty (Flat ℒ ≃o Face L) :=
  ⟨_, bodyN n d, bodyN_nonempty h, bodyN_compact h, bodyN_convex h, bodyN_affIso n d,
    flats_assoc h hd⟩

/-- `modelFlatsN` for every allowed model, the octonionic plane included
(`ProjectiveFaces.ModelFaces.modelFlats` at order three). -/
theorem modelFlatsAll (h : Allowed n d) :
    ∃ (M : ℕ) (L : Set (U M)), L.Nonempty ∧ IsCompact L ∧ Convex ℝ L ∧ AffIsoOn L (St n d) ∧
      ∃ (P : Type) (ℒ : Set (Set P)), IsProjectiveSpace ℒ ∧ HasProjDim ℒ (n - 1) ∧
        Nonempty (Flat ℒ ≃o Face L) := by
  by_cases hd : d = 8
  · have hn : n = 3 := by
      rcases h with ⟨-, h1 | h1 | h1⟩ | ⟨hn, -⟩ <;> omega
    subst hd hn
    exact ProjectiveFaces.ModelFaces.modelFlats h
  · exact modelFlatsN h hd

/-- **The face lattice of every model is modular** (`d = 1, 2, 4`, any `n ≥ 1`). -/
theorem modelModularN (h : Allowed n d) (hd : d ≠ 8) : FaceModular (bodyN n d) := by
  obtain ⟨P, ℒ, hP, -, ⟨e⟩⟩ := flats_assoc h hd
  exact ProjectiveFaces.Incidence.faceModular hP e

/-- **The model hypothesis `hModel4` of `ProjectiveFaces.Modular`.** Discharge it in
`ProjectiveFaces.Modular.modularIffFreeJoin_of'` by `modelHyp4`. -/
theorem modelHyp4 : ∀ n d : ℕ, 4 ≤ n → Allowed n d →
    ∃ (M : ℕ) (L : Set (U M)), L.Nonempty ∧ IsCompact L ∧ Convex ℝ L ∧ AffIsoOn L (St n d) ∧
      ∃ (P : Type) (ℒ : Set (Set P)), IsProjectiveSpace ℒ ∧ HasProjDim ℒ (n - 1) ∧
        Nonempty (Flat ℒ ≃o Face L) :=
  fun _ _ _ h => modelFlatsAll h

/-- **The model hypothesis `hModel` of `ProjectiveFaces.Modular.Main`** (orders
`n ≥ 3`, the octonionic plane included). -/
theorem modelHyp3 : ∀ n d : ℕ, 3 ≤ n → Allowed n d → ∃ (P : Type) (ℒ : Set (Set P)),
    IsProjectiveSpace ℒ ∧
      Nonempty (Flat ℒ ≃o {F : Set (Mat n) // Convex ℝ F ∧ IsExtreme ℝ (St n d) F}) := by
  intro n d _ h
  obtain ⟨M, L, -, -, -, hL, P, ℒ, hP, -, ⟨e⟩⟩ := modelFlatsAll h
  obtain ⟨e'⟩ := nonempty_faceIso hL
  exact ⟨P, ℒ, hP, ⟨(e : Flat ℒ ≃o FaceSet L).trans e'⟩⟩

end ProjectiveFaces.ModelFacesN
