module

public import ProjectiveFaces.Pyramid.Main
public import ProjectiveFaces.CompactLines.Checks

/-!
# Checks for the pyramid proposition

* Non-vacuity: the triangle (the standard simplex in `ℝ³`) is compact, convex, of positive
  dimension and satisfies (a) and (b); its faces do not form a projective plane, so by
  `midpointMeetIff` it is a pyramid over a strictly convex body (`triangle_isPyramid`). This
  exhibits witnesses for the hypotheses of every main statement.
* Junk check (dimension zero): a single point satisfies (a) and (b) vacuously but is neither a
  projective plane of faces nor a pyramid (`point_conditions`, `point_not_planeFaces`,
  `point_not_pyramid`), so the hypothesis of positive dimension cannot be dropped.
-/

@[expose] public section

open Set Module

namespace ProjectiveFaces.Pyramid.Checks

open ProjectiveFaces.Incidence (IsFaceOf IsPointFace IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines
open ProjectiveFaces.CompactLines.Triangle
open ProjectiveFaces.Pyramid

theorem vtx_ne : vtx 0 ≠ vtx 1 := by
  intro e
  have h1 : vtx 1 ∈ edge 0 := vtx_mem_edge (by decide)
  rw [← e] at h1
  exact vtx_not_mem_edge 0 h1

theorem triangle_dim : 1 ≤ finrank ℝ (vectorSpan ℝ T) :=
  one_le_finrank_vectorSpan (vtx_mem 0) (vtx_mem 1) vtx_ne

/-- The triangle satisfies (a) and (b). -/
theorem triangle_conditions : MidpointsInFrontier T ∧ MaxFacesMeetInPoint T :=
  ⟨midpoints_of_lineAxioms triangle_lineAxioms, triangle_lineAxioms.meet⟩

/-- The faces of the triangle do not form a projective plane: the edge opposite the first vertex
has only two vertices. -/
theorem triangle_not_planeFaces : ¬ PlaneFaces T := by
  intro hP
  obtain ⟨x, y, z, hx, hy, hz, hxe, hye, hze, hxy, hxz, hyz⟩ := hP.2.2.2.1 (edge 0) (edge_isLineFace 0)
  obtain ⟨i, rfl⟩ := extremePoints_T_subset hx
  obtain ⟨j, rfl⟩ := extremePoints_T_subset hy
  obtain ⟨k, rfl⟩ := extremePoints_T_subset hz
  have hi : i ≠ 0 := fun e => vtx_not_mem_edge 0 (e ▸ hxe)
  have hj : j ≠ 0 := fun e => vtx_not_mem_edge 0 (e ▸ hye)
  have hk : k ≠ 0 := fun e => vtx_not_mem_edge 0 (e ▸ hze)
  have hij : i ≠ j := fun e => hxy (e ▸ rfl)
  have hik : i ≠ k := fun e => hxz (e ▸ rfl)
  have hjk : j ≠ k := fun e => hyz (e ▸ rfl)
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- The triangle is a pyramid over a strictly convex body (a segment), as the pyramid proposition
predicts. -/
theorem triangle_isPyramid : ∃ B a, IsStrictBody B ∧ IsPyramid T B a :=
  ((midpointMeetIff T_isCompact T_convex triangle_dim).mp triangle_conditions).resolve_left
    triangle_not_planeFaces

/-- Non-vacuity of `midpointMeetIff`, `thickOrApex` and `lineFace_strict`: their hypotheses hold
for the triangle. -/
example : IsCompact T ∧ Convex ℝ T ∧ 1 ≤ finrank ℝ (vectorSpan ℝ T) ∧
    MidpointsInFrontier T ∧ MaxFacesMeetInPoint T :=
  ⟨T_isCompact, T_convex, triangle_dim, triangle_conditions⟩

/-- Non-vacuity of `conditions_of_pyramid`: a strictly convex base and a pyramid exist. -/
example : ∃ (K B : Set (Fin 3 → ℝ)) (a : Fin 3 → ℝ), IsStrictBody B ∧ IsPyramid K B a :=
  ⟨T, triangle_isPyramid⟩

/-- In the triangle the apex alternative of `thickOrApex` occurs. -/
example : ∃ B a, IsLineFace T B ∧ a ∈ T.extremePoints ℝ ∧ IsStrictBody B ∧ IsPyramid T B a :=
  (thickOrApex T_isCompact T_convex triangle_dim triangle_conditions.1
    triangle_conditions.2).resolve_left
    (fun h => triangle_not_planeFaces (planeFaces_of_thick T_isCompact T_convex
      triangle_lineAxioms h))

section Point

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (x : V)

/-- A point satisfies (a) and (b) vacuously. -/
theorem point_conditions : MidpointsInFrontier ({x} : Set V) ∧ MaxFacesMeetInPoint ({x} : Set V) := by
  refine ⟨fun p hp q hq hpq => ?_, fun L L' hL _ _ => ?_⟩
  · rw [extremePoints_singleton] at hp hq
    exact absurd (hp.trans hq.symm) hpq
  · exfalso
    obtain ⟨y, hy⟩ := lf_nonempty hL
    have hsub := lf_subset hL
    have : L = {x} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨(mem_singleton_iff.mp (hsub hy)) ▸ hy, fun z hz => hsub hz⟩
    exact lf_ne hL this

theorem point_not_planeFaces : ¬ PlaneFaces ({x} : Set V) := by
  intro hP
  obtain ⟨L, -, hL, -, -⟩ := hP.2.2.2.2
  obtain ⟨y, hy⟩ := lf_nonempty hL
  have hsub := lf_subset hL
  exact lf_ne hL (Set.eq_singleton_iff_unique_mem.mpr
    ⟨(mem_singleton_iff.mp (hsub hy)) ▸ hy, fun z hz => hsub hz⟩)

theorem point_not_pyramid : ¬ ∃ B a, IsStrictBody B ∧ IsPyramid ({x} : Set V) B a := by
  rintro ⟨B, a, hB, hP⟩
  obtain ⟨b, hb⟩ := nonempty_of_one_le_finrank hB.2.2.1
  have hsub : insert a B ⊆ ({x} : Set V) := hP.2 ▸ subset_convexHull ℝ _
  have ha : a = x := hsub (mem_insert a B)
  have hbx : b = x := hsub (mem_insert_of_mem a hb)
  exact apex_not_mem hP (by rw [ha, ← hbx]; exact hb)

end Point

end ProjectiveFaces.Pyramid.Checks
