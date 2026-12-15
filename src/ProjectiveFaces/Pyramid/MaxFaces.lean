module

public import ProjectiveFaces.Pyramid.Converse

/-!
# The maximal proper faces of a pyramid over a strictly convex body

For the pyramid `K` over a strictly convex body `B` with apex `a`, the nonempty maximal proper
faces are exactly the base `B` and the segments `[a, b]` with `b` an extreme point of `B`
(`pyramid_lineFace_iff`). A face strictly containing one of these contains the apex and the whole
base, hence is `K`.
-/

@[expose] public section

open Set Module

namespace ProjectiveFaces.Pyramid

open ProjectiveFaces.Incidence (IsFaceOf IsPointFace IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K B : Set V} {a : V}

omit [FiniteDimensional ℝ V] in
/-- A convex set containing the apex and the base contains the pyramid. -/
theorem pyramid_subset_of (hP : IsPyramid K B a) {G : Set V} (hGc : Convex ℝ G) (haG : a ∈ G)
    (hBG : B ⊆ G) : K ⊆ G := by
  rw [hP.2]
  exact convexHull_min (insert_subset haG hBG) hGc

/-- The base is a maximal proper face. -/
theorem base_isLineFace (hB : IsStrictBody B) (hP : IsPyramid K B a) : IsLineFace K B := by
  have hBf := base_isFace hB hP
  refine ⟨hBf.1, hB.nonempty, hBf.2, fun G hG hBG => ?_⟩
  by_cases hGB : G ⊆ B
  · exact Or.inl (le_antisymm hGB hBG)
  right
  obtain ⟨x, hxG, hxB⟩ := not_subset.mp hGB
  obtain ⟨θ, hθ, y, hy, rfl⟩ := (mem_pyramid_iff hB hP).mp (hG.2.subset hxG)
  have haG : a ∈ G := by
    rcases eq_or_lt_of_le hθ.2 with h1 | h1
    · subst h1
      exact absurd (by simpa using hy) hxB
    rcases eq_or_lt_of_le hθ.1 with h0 | h0
    · subst h0
      simpa using hxG
    · exact hG.2.left_mem_of_mem_openSegment (apex_mem hB hP) (base_subset hB hP hy) hxG
        (mem_openSegment_param h0 h1 y)
  exact le_antisymm hG.2.subset (pyramid_subset_of hP hG.1 haG hBG)

/-- For an extreme point `b` of the base, the segment `[a, b]` is a maximal proper face. -/
theorem segment_isLineFace (hB : IsStrictBody B) (hP : IsPyramid K B a) {b : V}
    (hb : b ∈ B.extremePoints ℝ) : IsLineFace K (segment ℝ a b) := by
  have hs := segment_isFace hB hP hb
  refine ⟨hs.1, ⟨a, left_mem_segment ℝ a b⟩, hs.2, fun G hG hsG => ?_⟩
  by_cases hGs : G ⊆ segment ℝ a b
  · exact Or.inl (le_antisymm hGs hsG)
  right
  obtain ⟨x, hxG, hxs⟩ := not_subset.mp hGs
  obtain ⟨θ, hθ, y, hy, rfl⟩ := (mem_pyramid_iff hB hP).mp (hG.2.subset hxG)
  have hθ0 : θ ≠ 0 := by
    rintro rfl
    exact hxs (by simpa using left_mem_segment ℝ a b)
  have hyG : y ∈ G := base_mem_of_face hB hP hG.2 hθ hθ0 hy hxG
  have hyb : y ≠ b := by
    rintro rfl
    exact hxs (by rw [segment_eq_image]; exact ⟨θ, hθ, rfl⟩)
  have haG : a ∈ G := hsG (left_mem_segment ℝ a b)
  have hbG : b ∈ G := hsG (right_mem_segment ℝ a b)
  -- `G ∩ B` is a face of `B` with two points, hence all of `B`
  have hGBe : IsExtreme ℝ B (G ∩ B) :=
    (hG.2.inter (base_isFace hB hP).1.2).mono (base_subset hB hP) inter_subset_right
  have hGBc : Convex ℝ (G ∩ B) := hG.1.inter hB.2.1
  have hGB : G ∩ B = B := by
    by_contra hne
    have hsubM : G ∩ B ⊆ B.extremePoints ℝ := fun z hz =>
      hB.2.2.2 (ProjectiveFaces.Faces.face_subset_intrinsicFrontier hGBe hne hz)
    have h1 := eq_singleton_of_subset_extremePoints hGBc hsubM ⟨hbG, hb.1⟩
    have h2 : y ∈ G ∩ B := ⟨hyG, hy⟩
    rw [h1] at h2
    exact hyb h2
  have hBG : B ⊆ G := fun z hz => (hGB.symm ▸ hz : z ∈ G ∩ B).1
  exact le_antisymm hG.2.subset (pyramid_subset_of hP hG.1 haG hBG)

/-- **Maximal faces of a pyramid.** The nonempty maximal proper faces of the pyramid over a
strictly convex body `B` with apex `a` are exactly `B` and the segments `[a, b]` with `b` an
extreme point of `B`. -/
theorem pyramid_lineFace_iff (hB : IsStrictBody B) (hP : IsPyramid K B a) {L : Set V} :
    IsLineFace K L ↔ L = B ∨ ∃ b ∈ B.extremePoints ℝ, L = segment ℝ a b := by
  constructor
  · exact pyramid_lineFace hB hP
  · rintro (rfl | ⟨b, hb, rfl⟩)
    · exact base_isLineFace hB hP
    · exact segment_isLineFace hB hP hb

end ProjectiveFaces.Pyramid
