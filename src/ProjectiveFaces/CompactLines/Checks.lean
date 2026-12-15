module

public import ProjectiveFaces.CompactLines.Continuity
public import ProjectiveFaces.CompactLines.Strict
public import Mathlib.Analysis.Convex.StdSimplex

/-!
# Checks: the triangle, excluded cases and default values

The standard triangle `T = stdSimplex ℝ (Fin 3)` in `ℝ³` satisfies `LineAxioms T`: its line
faces are its three edges, two vertices lie on a common edge, and two distinct edges meet in a
vertex. So the hypotheses of `compactLines`, `compactExt`, `joinContinuous`, `meetContinuous` and
`containingLineContinuous` are jointly satisfiable (`Triangle.triangle_lineAxioms` and the examples
below). The triangle is a pyramid over a segment, the second alternative of the pyramid
proposition. A concrete body whose faces form a projective plane is a model `S₃(D)`; its face
lattice is computed elsewhere, so no example of `PlaneFaces` is given here.

The checks below record that `LineAxioms` fails for the empty set and in a space with at most one
point, and the default values of `join`, `meet` and `containingLine` off their domains.
-/

@[expose] public section

namespace ProjectiveFaces.CompactLines

open Set TopologicalSpace
open ProjectiveFaces.Incidence (IsFaceOf IsLineFace PlaneFaces)

section Junk

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `LineAxioms` requires two distinct points, so it fails in a space with at most one point
(for instance dimension zero). -/
theorem not_lineAxioms_of_subsingleton [Subsingleton V] (K : Set V) : ¬ LineAxioms K := by
  rintro ⟨⟨p, -, q, -, hpq⟩, -, -⟩
  exact hpq (Subsingleton.elim p q)

/-- `LineAxioms` fails for the empty set. -/
theorem not_lineAxioms_empty : ¬ LineAxioms (∅ : Set V) := by
  rintro ⟨⟨p, hp, -⟩, -, -⟩
  exact hp.1

omit [NormedSpace ℝ V] in
/-- Default value of `meet` on disjoint sets. -/
theorem meet_of_disjoint {L L' : Set V} (h : L ∩ L' = ∅) : meet L L' = 0 := by
  have : ¬ (L ∩ L').Nonempty := by rw [h]; exact not_nonempty_empty
  simp only [meet, this, ↓reduceDIte]

/-- Default value of `join` when no line face contains both points, e.g. for the empty set. -/
theorem join_empty (p q : V) : join (∅ : Set V) p q = {p} := by
  have : ¬ ∃ C : NonemptyCompacts V, IsLineFace (∅ : Set V) (C : Set V) ∧ p ∈ C ∧ q ∈ C := by
    rintro ⟨C, hC, -, -⟩
    obtain ⟨x, hx⟩ := C.nonempty
    exact lf_subset hC hx
  simp only [join, this, ↓reduceDIte]

/-- Default value of `containingLine` for the empty set. -/
theorem containingLine_empty (x : V) : containingLine (∅ : Set V) x = {x} := by
  have : ¬ ∃ C : NonemptyCompacts V, IsLineFace (∅ : Set V) (C : Set V) ∧ x ∈ C := by
    rintro ⟨C, hC, -⟩
    obtain ⟨y, hy⟩ := C.nonempty
    exact lf_subset hC hy
  simp only [containingLine, this, ↓reduceDIte]

end Junk

namespace Triangle

-- `stdSimplex` and its basic lemmas are deprecated at the pinned Mathlib in favour of a new
-- convex-space API; the set-level versions are what is needed here.
set_option linter.deprecated false

/-- The standard triangle in `ℝ³`. -/
abbrev T : Set (Fin 3 → ℝ) := stdSimplex ℝ (Fin 3)

/-- The vertex `eᵢ`. -/
noncomputable abbrev vtx (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

/-- The edge opposite the vertex `eₖ`. -/
def edge (k : Fin 3) : Set (Fin 3 → ℝ) := {x ∈ T | (LinearMap.proj k : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) x = 0}

theorem sum_three (x : Fin 3 → ℝ) (hx : x ∈ T) : x 0 + x 1 + x 2 = 1 := by
  have := hx.2
  rwa [Fin.sum_univ_three] at this

theorem vtx_mem (i : Fin 3) : vtx i ∈ T := single_mem_stdSimplex ℝ i

theorem vtx_mem_edge {i k : Fin 3} (h : k ≠ i) : vtx i ∈ edge k :=
  ⟨vtx_mem i, by simp [vtx, Pi.single_eq_of_ne h]⟩

theorem vtx_not_mem_edge (k : Fin 3) : vtx k ∉ edge k := by
  intro h
  have := h.2
  simp [vtx] at this

theorem edge_face (k : Fin 3) : Convex ℝ (edge k) ∧ IsExtreme ℝ T (edge k) :=
  ⟨ProjectiveFaces.Faces.convex_level (convex_stdSimplex ℝ (Fin 3)) _ 0,
    ProjectiveFaces.Faces.isExtreme_level _ fun _ hy => hy.1 k⟩

theorem vtx_extreme (i : Fin 3) : vtx i ∈ T.extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨vtx_mem i, fun x hx y hy hseg => ?_⟩
  obtain ⟨a, b, ha, hb, hab, hxy⟩ := hseg
  have hco : ∀ j, a * x j + b * y j = vtx i j := fun j => by
    have := congrFun hxy j
    simpa using this
  have hzero : ∀ j, j ≠ i → x j = 0 := by
    intro j hj
    have h := hco j
    simp only [vtx, Pi.single_eq_of_ne hj] at h
    have h1 := hx.1 j
    have h2 := hy.1 j
    nlinarith [mul_nonneg ha.le h1, mul_nonneg hb.le h2]
  have hsum := hx.2
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [vtx, Pi.single_eq_same]
    have : ∑ t, x t = x j := by
      rw [Finset.sum_eq_single j (fun t _ ht => hzero t ht) (by simp)]
    linarith
  · rw [hzero j hj]
    simp [vtx, Pi.single_eq_of_ne hj]

theorem extremePoints_T_subset : T.extremePoints ℝ ⊆ range vtx := by
  have h : convexHull ℝ (range vtx) = T := by
    exact convexHull_rangle_single_eq_stdSimplex ℝ (Fin 3)
  rw [← h]
  exact extremePoints_convexHull_subset

theorem convexHull_vtx : convexHull ℝ (range vtx) = T := by
  exact convexHull_rangle_single_eq_stdSimplex ℝ (Fin 3)

/-- A face of `T` containing all three vertices is `T`; one missing `eₖ` lies in the edge
opposite `eₖ`. -/
theorem face_subset_edge {G : Set (Fin 3 → ℝ)} (hGc : Convex ℝ G) (hG : IsExtreme ℝ T G)
    {k : Fin 3} (hk : vtx k ∉ G) : G ⊆ edge k := by
  have hcpt : IsCompact G := isCompact_of_face (isCompact_stdSimplex ℝ (Fin 3)) hGc hG
  rw [← ProjectiveFaces.Hull.exactExt hcpt hGc, hG.extremePoints_eq]
  refine convexHull_min ?_ (edge_face k).1
  rintro x ⟨hxG, hxT⟩
  obtain ⟨i, rfl⟩ := extremePoints_T_subset hxT
  have hik : k ≠ i := fun e => hk (e ▸ hxG)
  exact vtx_mem_edge hik

theorem face_eq_T {G : Set (Fin 3 → ℝ)} (hGc : Convex ℝ G) (hG : IsExtreme ℝ T G)
    (h : ∀ i, vtx i ∈ G) : G = T := by
  refine hG.1.antisymm ?_
  rw [← convexHull_vtx]
  exact convexHull_min (by rintro _ ⟨i, rfl⟩; exact h i) hGc

theorem exists_third : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide

theorem edge_isLineFace (k : Fin 3) : IsLineFace T (edge k) := by
  obtain ⟨i, hik, -⟩ := exists_third k k
  refine ⟨edge_face k, ⟨vtx i, vtx_mem_edge hik.symm⟩, fun e => vtx_not_mem_edge k (e ▸ vtx_mem k),
    fun G hG hsub => ?_⟩
  by_cases hk : vtx k ∈ G
  · right
    refine face_eq_T hG.1 hG.2 fun i => ?_
    by_cases hi : i = k
    · exact hi ▸ hk
    · exact hsub (vtx_mem_edge (Ne.symm hi))
  · left
    exact (face_subset_edge hG.1 hG.2 hk).antisymm hsub

theorem isLineFace_T {L : Set (Fin 3 → ℝ)} (hL : IsLineFace T L) : ∃ k, L = edge k := by
  by_cases h : ∀ i, vtx i ∈ L
  · exact absurd (face_eq_T (lf_convex hL) (lf_isExtreme hL) h) (lf_ne hL)
  · push Not at h
    obtain ⟨k, hk⟩ := h
    have hsub := face_subset_edge (lf_convex hL) (lf_isExtreme hL) hk
    rcases lf_max hL (edge_face k).1 (edge_face k).2 hsub with e | e
    · exact ⟨k, e.symm⟩
    · exact absurd (e ▸ vtx_mem k) (vtx_not_mem_edge k)

theorem edge_inter {j k m : Fin 3} (hjk : j ≠ k) (hmj : m ≠ j) (hmk : m ≠ k) :
    edge j ∩ edge k = {vtx m} := by
  ext y
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hyT, hyj⟩, ⟨-, hyk⟩⟩
    simp only [LinearMap.proj_apply] at hyj hyk
    have hs := sum_three y hyT
    funext t
    by_cases htj : t = j
    · subst htj; rw [hyj]; simp [vtx, Pi.single_eq_of_ne hmj.symm]
    by_cases htk : t = k
    · subst htk; rw [hyk]; simp [vtx, Pi.single_eq_of_ne hmk.symm]
    have htm : t = m := by
      apply Fin.ext
      have := Fin.val_ne_of_ne htj; have := Fin.val_ne_of_ne htk
      have := Fin.val_ne_of_ne hjk; have := Fin.val_ne_of_ne hmj; have := Fin.val_ne_of_ne hmk
      omega
    subst htm
    simp only [vtx, Pi.single_eq_same]
    fin_cases j <;> fin_cases k <;> fin_cases t <;> simp_all
  · rintro rfl
    exact ⟨vtx_mem_edge hmj.symm, vtx_mem_edge hmk.symm⟩

/-- **Non-vacuity.** The standard triangle satisfies the line axioms. -/
theorem triangle_lineAxioms : LineAxioms T := by
  refine ⟨⟨vtx 0, vtx_extreme 0, vtx 1, vtx_extreme 1, ?_⟩, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [vtx] at this
  · intro p hp q hq hpq
    obtain ⟨i, rfl⟩ := extremePoints_T_subset hp
    obtain ⟨j, rfl⟩ := extremePoints_T_subset hq
    obtain ⟨k, hki, hkj⟩ := exists_third i j
    exact ⟨edge k, edge_isLineFace k, vtx_mem_edge hki, vtx_mem_edge hkj⟩
  · intro L L' hL hL' hne
    obtain ⟨j, rfl⟩ := isLineFace_T hL
    obtain ⟨k, rfl⟩ := isLineFace_T hL'
    have hjk : j ≠ k := fun e => hne (e ▸ rfl)
    obtain ⟨m, hmj, hmk⟩ := exists_third j k
    exact ⟨vtx m, edge_inter hjk hmj hmk⟩

theorem T_isCompact : IsCompact T := isCompact_stdSimplex ℝ (Fin 3)

theorem T_convex : Convex ℝ T := convex_stdSimplex ℝ (Fin 3)

example : IsClosed (lineSet T) ∧ IsCompact (lineSet T) :=
  compactLines T_isCompact T_convex triangle_lineAxioms

example : IsClosed (T.extremePoints ℝ) ∧ IsCompact (T.extremePoints ℝ) :=
  compactExt T_isCompact T_convex triangle_lineAxioms

example : ContinuousOn (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) => join T x.1 x.2)
    {x | x.1 ∈ T.extremePoints ℝ ∧ x.2 ∈ T.extremePoints ℝ ∧ x.1 ≠ x.2} :=
  joinContinuous T_isCompact T_convex triangle_lineAxioms

example : ContinuousOn (containingLine T) (intrinsicFrontier ℝ T \ T.extremePoints ℝ) :=
  containingLineContinuous T_isCompact T_convex triangle_lineAxioms

/-- The domain of `joinContinuous` is nonempty for the triangle. -/
example : (vtx 0, vtx 1) ∈
    {x : (Fin 3 → ℝ) × (Fin 3 → ℝ) | x.1 ∈ T.extremePoints ℝ ∧ x.2 ∈ T.extremePoints ℝ ∧
      x.1 ≠ x.2} :=
  ⟨vtx_extreme 0, vtx_extreme 1, fun h => by have := congrFun h 0; simp [vtx] at this⟩

/-- The domain of `meetContinuous` is nonempty for the triangle. -/
example : ∃ x : NonemptyCompacts (Fin 3 → ℝ) × NonemptyCompacts (Fin 3 → ℝ),
    IsLineFace T (x.1 : Set _) ∧ IsLineFace T (x.2 : Set _) ∧ x.1 ≠ x.2 := by
  refine ⟨(lf_toNC (edge_isLineFace 0) T_isCompact, lf_toNC (edge_isLineFace 1) T_isCompact),
    edge_isLineFace 0, edge_isLineFace 1, fun h => ?_⟩
  have h' : edge 0 = edge 1 := by
    have := congrArg (fun C : NonemptyCompacts (Fin 3 → ℝ) => (C : Set (Fin 3 → ℝ))) h
    simpa using this
  exact vtx_not_mem_edge 0 (h' ▸ vtx_mem_edge (by decide : (1 : Fin 3) ≠ 0))

end Triangle

end ProjectiveFaces.CompactLines
