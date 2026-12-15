module

public import ProjectiveFaces.PlaneTopology.Main

/-!
# Checks for the plane topology statements

Junk-value and degenerate-case checks. The hypothesis `PlaneFaces K` fails for the empty set, for a
point and for a triangle (whose edges have only two extreme points), so none of these degenerate
sets reaches the theorems. Spheres of different dimensions are not homeomorphic, so the common
dimension is meaningful; `d ≥ 1` excludes the zero-sphere, and no natural subtraction occurs in
`dim K = 3d + 2` or `dim L = d + 1`.
-/

@[expose] public section

namespace ProjectiveFaces.PlaneTopology.Checks

open Set Metric
open ProjectiveFaces.Incidence (PlaneFaces)
open ProjectiveFaces.CompactLines

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

example : ¬ PlaneFaces (∅ : Set V) := fun h => not_lineAxioms_empty h.lineAxioms

example (x : V) : ¬ PlaneFaces ({x} : Set V) := by
  intro h
  obtain ⟨p, hp, q, hq, hpq⟩ := h.lineAxioms.two_points
  exact hpq ((extremePoints_subset hp).trans (extremePoints_subset hq).symm)

/-- A triangle does not have a projective plane of faces: its edges have two extreme points. -/
example : ¬ PlaneFaces Triangle.T := by
  intro h
  obtain ⟨a, b, c, ha, hb, hc, haL, hbL, hcL, hab, hac, hbc⟩ :=
    h.2.2.2.1 (Triangle.edge 0) (Triangle.edge_isLineFace 0)
  have hsub : ∀ y ∈ Triangle.T.extremePoints ℝ, y ∈ Triangle.edge 0 →
      y = Triangle.vtx 1 ∨ y = Triangle.vtx 2 := by
    intro y hy hyL
    obtain ⟨i, rfl⟩ := Triangle.extremePoints_T_subset hy
    fin_cases i
    · exact absurd hyL (Triangle.vtx_not_mem_edge 0)
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hsub a ha haL with rfl | rfl <;> rcases hsub b hb hbL with rfl | rfl <;>
    rcases hsub c hc hcL with rfl | rfl <;> simp_all

/-- The circle and the two-sphere are not homeomorphic. -/
example : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨fun e => absurd (sphereDim_eq (a := 1) (b := 2) (Homeomorph.refl _) e) (by decide)⟩

end ProjectiveFaces.PlaneTopology.Checks
