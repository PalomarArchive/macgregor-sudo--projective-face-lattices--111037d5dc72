module

public import ProjectiveFaces.Faces.Exposed
public import ProjectiveFaces.Homogeneous.FaceIso
public import ProjectiveFaces.Homogeneous.Affine

/-!
# Satisfiability and boundary checks for the face statements

Concrete witnesses on the segment `[0, 1] ⊆ ℝ` showing that the hypotheses of the main
statements can hold together, and checks that the nonemptiness hypotheses are needed.
-/

@[expose] public section

namespace ProjectiveFaces.Faces.Checks

open Set Module ProjectiveFaces.Homogeneous

/-- `{0}` is a face of `[0, 1]`. -/
theorem zero_face : IsExtreme ℝ (Icc (0 : ℝ) 1) {0} := by
  refine ⟨by simp, ?_⟩
  rintro x ⟨hx0, -⟩ y ⟨hy0, -⟩ z hz ⟨a, b, ha, hb, -, hab⟩
  rw [mem_singleton_iff] at hz ⊢
  subst hz
  simp only [smul_eq_mul] at hab
  nlinarith [mul_nonneg ha.le hx0, mul_nonneg hb.le hy0]

/-- `{0}` is a maximal proper face of `[0, 1]`. -/
theorem zero_face_maximal (H : Set ℝ) (hH : Convex ℝ H) (hHe : IsExtreme ℝ (Icc 0 1) H)
    (h0 : ({0} : Set ℝ) ⊆ H) : H = {0} ∨ H = Icc 0 1 := by
  by_cases hsub : H ⊆ {0}
  · exact Or.inl (Subset.antisymm hsub h0)
  right
  obtain ⟨x, hxH, hx0⟩ := not_subset.1 hsub
  have hxI := hHe.1 hxH
  have hxpos : 0 < x := lt_of_le_of_ne hxI.1 (Ne.symm hx0)
  have h0H : (0 : ℝ) ∈ H := h0 rfl
  -- `x / 2 ∈ H` lies strictly between `0` and `1`, so `1 ∈ H`
  have hmid : x / 2 ∈ H := by
    have := hH h0H hxH (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using this
  have h1 : (1 : ℝ) ∈ H := by
    refine hHe.2 (x := 1) (y := 0) (by simp) (by simp) hmid ?_
    refine ⟨x / 2, 1 - x / 2, by positivity, by linarith [hxI.2], by ring, by simp⟩
  refine Subset.antisymm hHe.1 fun t ht => ?_
  have := hH h0H h1 (a := 1 - t) (b := t) (by linarith [ht.2]) ht.1 (by ring)
  simpa using this

theorem zero_ne_Icc : ({0} : Set ℝ) ≠ Icc 0 1 := by
  intro h
  have : (1 : ℝ) ∈ ({0} : Set ℝ) := h ▸ (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
  simp at this

/-- Lemma 2.1 has satisfiable hypotheses. -/
example : ∃ h : ℝ × ℝ →ₗ[ℝ] ℝ, (∃ p ∈ liftCone (Icc (0 : ℝ) 1), h p ≠ 0) ∧
    (∀ p ∈ liftCone (Icc (0 : ℝ) 1), 0 ≤ h p) ∧
    ∀ p : ℝ × ℝ, (p ∈ liftCone (Icc (0 : ℝ) 1) ∧ h p = 0 ↔ p ∈ liftCone ({0} : Set ℝ)) :=
  exposeCoatom (convex_Icc 0 1) (convex_singleton 0) zero_face (singleton_nonempty 0) zero_ne_Icc
    zero_face_maximal

example : ({0} : Set ℝ) = Icc 0 1 ∩ (affineSpan ℝ ({0} : Set ℝ) : Set ℝ) :=
  faceSpanCut zero_face (convex_singleton 0) (singleton_nonempty 0)

example : finrank ℝ (vectorSpan ℝ ({0} : Set ℝ)) < finrank ℝ (vectorSpan ℝ (Icc (0 : ℝ) 1)) :=
  finrank_vectorSpan_lt_of_face zero_face (convex_singleton 0) (singleton_nonempty 0) zero_ne_Icc

example : IsClosed ({0} : Set ℝ) := isClosed_face isClosed_Icc zero_face (convex_singleton 0)

example : ({0} : Set ℝ) ⊆ intrinsicFrontier ℝ (Icc 0 1) :=
  face_subset_intrinsicFrontier zero_face zero_ne_Icc

/-- The chain `∅ ⊂ {0} ⊂ [0, 1]` of faces satisfies the hypotheses of `finiteFaceLength`. -/
example : 2 ≤ finrank ℝ (vectorSpan ℝ (Icc (0 : ℝ) 1)) + 1 := by
  refine finiteFaceLength (K := Icc (0 : ℝ) 1) ![∅, {0}, Icc 0 1] ?_ ?_
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    · simp
    · show ({0} : Set ℝ) ⊂ Icc 0 1
      exact ssubset_of_subset_of_ne (by simp) zero_ne_Icc
  · intro i
    fin_cases i
    · exact ⟨convex_empty, ⟨empty_subset _, fun _ _ _ _ _ h => h.elim⟩⟩
    · exact ⟨convex_singleton 0, zero_face⟩
    · exact ⟨convex_Icc 0 1, IsExtreme.rfl⟩

example : convexHull ℝ ((Icc (0 : ℝ) 1).extremePoints ℝ) = Icc 0 1 :=
  Hull.exactExt isCompact_Icc (convex_Icc 0 1)

example : IsClosed (liftCone (Icc (0 : ℝ) 1) : Set (ℝ × ℝ)) :=
  liftCone_isClosed isCompact_Icc (convex_Icc 0 1)

/-- Boundary check: without nonemptiness the dimension drop fails (`∅` is a proper face of a
point, both of affine dimension `0`). -/
example : ¬ (finrank ℝ (vectorSpan ℝ (∅ : Set ℝ)) < finrank ℝ (vectorSpan ℝ ({0} : Set ℝ))) := by
  rw [vectorSpan_empty, vectorSpan_singleton, finrank_bot]
  exact lt_irrefl 0

/-- Boundary check: `lift_span` needs nonemptiness, since the span of the empty lift is zero. -/
example : finrank ℝ (Submodule.span ℝ (liftPt '' (∅ : Set ℝ))) ≠
    finrank ℝ (vectorSpan ℝ (∅ : Set ℝ)) + 1 := by
  rw [image_empty, Submodule.span_empty, vectorSpan_empty, finrank_bot, finrank_bot]
  omega

/-- The empty face lifts to the zero cone. -/
example : liftCone (∅ : Set ℝ) = ⊥ := liftCone_empty

end ProjectiveFaces.Faces.Checks
