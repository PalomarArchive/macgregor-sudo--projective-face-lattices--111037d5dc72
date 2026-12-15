module

public import ProjectiveFaces.ModelFaces.Plane

/-!
# The models as bodies in `ℝ^N`: Theorem A's hypotheses hold

A linear isomorphism carries faces to faces, extreme points to extreme points, and hence the
property `PlaneFaces` (the faces form a projective plane) from a body to its image
(`planeFaces_image`). Transporting `St 3 d` into coordinates `ℝ^N` by a basis gives a nonempty
compact convex body `K` affinely isomorphic to `St 3 d` whose face lattice is order-isomorphic to
the flats of a projective plane (`modelFlats`), and whose face lattice is modular
(`modelModular`). With `r = 2` these are exactly the hypotheses of Theorem A
(`ProjectiveFacesTargets.projectiveFaces`), so that statement is not vacuous; `modelFlats_st31` is
the instance `St 3 1`.

Reference: the paper's Theorem A and the description of the faces of `St_3(D)` after
Definition 2.6.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.ModelFaces

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Spectral
  ProjectiveFaces.Minors ProjectiveFaces.Incidence Set

set_option linter.unusedSectionVars false

section Transport

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  (e : V ≃ₗ[ℝ] W)

theorem image_symm_image' (s : Set W) : e '' (e.symm '' s) = s := by
  rw [image_image]; simp

theorem symm_image_image' (s : Set V) : e.symm '' (e '' s) = s := by
  rw [image_image]; simp

theorem isFaceOf_image {K F : Set V} (hF : IsFaceOf K F) : IsFaceOf (e '' K) (e '' F) := by
  refine ⟨hF.1.linear_image e.toLinearMap, ⟨image_mono hF.2.1, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ ⟨a, b, ha, hb, hab, hxy⟩
  have : a • x + b • y = z := e.injective (by rw [map_add, map_smul, map_smul]; exact hxy)
  exact ⟨x, hF.2.2 hx hy hz ⟨a, b, ha, hb, hab, this⟩, rfl⟩

theorem isFaceOf_image_iff {K F : Set V} : IsFaceOf (e '' K) (e '' F) ↔ IsFaceOf K F := by
  refine ⟨fun h => ?_, isFaceOf_image e⟩
  have := isFaceOf_image e.symm h
  rwa [symm_image_image', symm_image_image'] at this

theorem image_inj' {s t : Set V} : e '' s = e '' t ↔ s = t :=
  (image_injective.2 e.injective).eq_iff

theorem isPointFace_image_iff {K F : Set V} : IsPointFace (e '' K) (e '' F) ↔ IsPointFace K F := by
  refine and_congr (isFaceOf_image_iff e) ⟨fun ⟨p, hp⟩ => ⟨e.symm p, ?_⟩, fun ⟨p, hp⟩ =>
    ⟨e p, by rw [hp, image_singleton]⟩⟩
  rw [← image_inj' e, hp, image_singleton, LinearEquiv.apply_symm_apply]

theorem isLineFace_image_iff {K L : Set V} : IsLineFace (e '' K) (e '' L) ↔ IsLineFace K L := by
  refine and_congr (isFaceOf_image_iff e) (and_congr image_nonempty
    (and_congr (not_congr (image_inj' e)) ⟨fun h G hG hLG => ?_, fun h G hG hLG => ?_⟩))
  · rcases h _ ((isFaceOf_image_iff e).2 hG) (image_mono hLG) with h1 | h1
    · exact Or.inl ((image_inj' e).1 h1)
    · exact Or.inr ((image_inj' e).1 h1)
  · rw [← image_symm_image' e G] at hG hLG ⊢
    rw [isFaceOf_image_iff] at hG
    rw [image_subset_image_iff e.injective] at hLG
    rcases h _ hG hLG with h1 | h1
    · exact Or.inl (by rw [h1])
    · exact Or.inr (by rw [h1])

/-- `PlaneFaces` is invariant under linear isomorphisms. -/
theorem planeFaces_image {K : Set V} (hK : PlaneFaces K) : PlaneFaces (e '' K) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hK
  have hext : e '' extremePoints ℝ K = extremePoints ℝ (e '' K) := image_extremePoints e K
  have mext : ∀ x, e x ∈ extremePoints ℝ (e '' K) ↔ x ∈ extremePoints ℝ K := fun x => by
    rw [← hext]; exact e.injective.mem_set_image
  have mem : ∀ {x : V} {S : Set V}, e x ∈ e '' S ↔ x ∈ S := e.injective.mem_set_image
  have ex : ∀ G : Set W, ∃ G₀, G = e '' G₀ := fun G => ⟨_, (image_symm_image' e G).symm⟩
  refine ⟨fun F hF hne hFK => ?_, fun p hp q hq hpq => ?_, fun L L' hL hL' hLL' => ?_,
    fun L hL => ?_, ?_⟩
  · obtain ⟨F₀, rfl⟩ := ex F
    rcases h1 F₀ ((isFaceOf_image_iff e).1 hF) (image_nonempty.1 hne)
      (fun h => hFK (by rw [h])) with h | h
    · exact Or.inl ((isPointFace_image_iff e).2 h)
    · exact Or.inr ((isLineFace_image_iff e).2 h)
  · obtain ⟨p₀, rfl⟩ := e.surjective p
    obtain ⟨q₀, rfl⟩ := e.surjective q
    obtain ⟨L, ⟨hL, hpL, hqL⟩, hu⟩ := h2 p₀ ((mext p₀).1 hp) q₀ ((mext q₀).1 hq)
      (fun h => hpq (by rw [h]))
    refine ⟨e '' L, ⟨(isLineFace_image_iff e).2 hL, mem.2 hpL, mem.2 hqL⟩,
      fun L' ⟨hL', hpL', hqL'⟩ => ?_⟩
    obtain ⟨L₀, rfl⟩ := ex L'
    rw [hu L₀ ⟨(isLineFace_image_iff e).1 hL', mem.1 hpL', mem.1 hqL'⟩]
  · obtain ⟨L₀, rfl⟩ := ex L
    obtain ⟨L₀', rfl⟩ := ex L'
    obtain ⟨p, ⟨hp, hpL, hpL'⟩, hu⟩ := h3 L₀ L₀' ((isLineFace_image_iff e).1 hL)
      ((isLineFace_image_iff e).1 hL') (fun h => hLL' (by rw [h]))
    refine ⟨e p, ⟨(mext p).2 hp, mem.2 hpL, mem.2 hpL'⟩, fun x ⟨hx, hxL, hxL'⟩ => ?_⟩
    obtain ⟨x₀, rfl⟩ := e.surjective x
    rw [hu x₀ ⟨(mext x₀).1 hx, mem.1 hxL, mem.1 hxL'⟩]
  · obtain ⟨L₀, rfl⟩ := ex L
    obtain ⟨a, b, c, ha, hb, hc, haL, hbL, hcL, hab, hac, hbc⟩ :=
      h4 L₀ ((isLineFace_image_iff e).1 hL)
    exact ⟨e a, e b, e c, (mext a).2 ha, (mext b).2 hb, (mext c).2 hc, mem.2 haL, mem.2 hbL,
      mem.2 hcL, e.injective.ne hab, e.injective.ne hac, e.injective.ne hbc⟩
  · obtain ⟨L, L', hL, hL', hne⟩ := h5
    exact ⟨e '' L, e '' L', (isLineFace_image_iff e).2 hL, (isLineFace_image_iff e).2 hL',
      fun h => hne ((image_inj' e).1 h)⟩

end Transport

/-! ### Coordinates -/

/-- The dimension of `Mat 3` over `ℝ` (it is `72`). -/
abbrev matDim : ℕ := Module.finrank ℝ (Mat 3)

/-- Coordinates on `Mat 3` from a basis. -/
def coordEquiv : Mat 3 ≃ₗ[ℝ] U matDim := (Module.finBasis ℝ (Mat 3)).equivFun

/-- The model `St 3 d` in coordinates. -/
def modelBody (d : ℕ) : Set (U matDim) := coordEquiv '' St 3 d

variable {d : ℕ}

theorem continuous_coordEquiv : Continuous coordEquiv :=
  LinearMap.continuous_of_finiteDimensional coordEquiv.toLinearMap

theorem modelBody_affIso (d : ℕ) : AffIsoOn (modelBody d) (St 3 d) := by
  refine ⟨coordEquiv.symm.toLinearMap.toAffineMap, coordEquiv.toLinearMap.toAffineMap,
    ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; simpa using hx
  · intro x hx; exact ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩; simp
  · intro y _; simp

theorem modelBody_nonempty (h : Allowed 3 d) : (modelBody d).Nonempty :=
  ⟨_, _, (allowedPackage h).idem_subset_st ((diagFrame (one_le_of_allowed h)).1 0), rfl⟩

theorem modelBody_compact (h : Allowed 3 d) : IsCompact (modelBody d) :=
  (allowedPackage h).isCompact_st.image continuous_coordEquiv

theorem modelBody_convex (h : Allowed 3 d) : Convex ℝ (modelBody d) :=
  (allowedPackage h).convex_st.linear_image coordEquiv.toLinearMap

/-- The faces of `St 3 d`, in coordinates, form a projective plane. -/
theorem modelBody_plane (h : Allowed 3 d) : PlaneFaces (modelBody d) :=
  planeFaces_image coordEquiv (modelPlane h)

/-- **Theorem A's hypotheses for the models of order three** (`d = 1, 2, 4, 8`, `r = 2`): a
nonempty compact convex body in `ℝ^N`, affinely isomorphic to `St 3 d`, whose face lattice is
order-isomorphic to the flats of a projective space of dimension two. -/
theorem modelFlats (h : Allowed 3 d) :
    ∃ (N : ℕ) (K : Set (U N)), K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ AffIsoOn K (St 3 d) ∧
      ∃ (P : Type) (ℒ : Set (Set P)), IsProjectiveSpace ℒ ∧ HasProjDim ℒ 2 ∧
        Nonempty (Flat ℒ ≃o Face K) :=
  ⟨matDim, modelBody d, modelBody_nonempty h, modelBody_compact h, modelBody_convex h,
    modelBody_affIso d,
    (thickRank_iff_flats (modelBody_compact h) (modelBody_convex h)).1 (modelBody_plane h)⟩

/-- The instance `St 3 1` (the real projective plane) of `modelFlats`. -/
theorem modelFlats_st31 :
    ∃ (N : ℕ) (K : Set (U N)), K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ AffIsoOn K (St 3 1) ∧
      ∃ (P : Type) (ℒ : Set (Set P)), IsProjectiveSpace ℒ ∧ HasProjDim ℒ 2 ∧
        Nonempty (Flat ℒ ≃o Face K) :=
  modelFlats (Or.inl ⟨by norm_num, Or.inl rfl⟩)

/-- **The face lattice of each model of order three is modular.** -/
theorem modelModular (h : Allowed 3 d) : FaceModular (modelBody d) := by
  obtain ⟨P, ℒ, hP, -, ⟨iso⟩⟩ :=
    (thickRank_iff_flats (modelBody_compact h) (modelBody_convex h)).1 (modelBody_plane h)
  exact faceModular hP iso

end ProjectiveFaces.ModelFaces
