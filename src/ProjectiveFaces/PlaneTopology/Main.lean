module

public import ProjectiveFaces.PlaneTopology.Chart
public import ProjectiveFaces.Canonical

/-!
# Topology of a projective plane of faces

**Theorem 2.4** (D. Labardini-Fragoso, M. Neumann-Coto, M. Takane, *Cones and convex bodies with
modular face lattices*, Proc. Amer. Math. Soc. 140 (2012), 4337–4350, Lemmas 4–5, proof of
Theorem 1 and §4; the dimension count `3d + 2` is proved here, not imported). Let `K` be a compact
convex set whose faces form a projective plane. Then

* the extreme points of `K` and the line faces of `K` (in the Hausdorff metric) form compact
  spaces;
* the join of two distinct extreme points and the meet of two distinct line faces depend
  continuously on them;
* the relative boundary of `K` is the union of the line faces;
* the relative boundary of every line face `L` is the set of extreme points of `K` on `L`, and is
  homeomorphic to the `d`-sphere for one `d ≥ 1` common to all line faces, with `dim L = d + 1`;
* `dim K = 3d + 2`.

Compactness and continuity come from `ProjectiveFaces.CompactLines`; the common dimension from
perspectivities (`perspectivity`, `commonLineDim`); the dimension of `K` from two continuous
injections between open sets of the punctured boundary sphere and of `ℝ^d × ℝ^d × ℝ^{d+1}`
(`finrank_eq_three_mul_add_two`).
-/

@[expose] public section

namespace ProjectiveFaces.PlaneTopology

open Set Module Metric TopologicalSpace
open ProjectiveFaces.Incidence (IsFaceOf IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

/-- **Theorem 2.4.** In a projective plane of faces the extreme points and the line faces form
compact spaces, with continuous join and meet on distinct pairs; the relative boundary of `K` is
the union of the line faces; the relative boundary of every line face `L` is `L ∩ ext K` and is a
sphere of one common dimension `d ≥ 1`, with `dim L = d + 1`; and `dim K = 3d + 2`. -/
theorem planeTopology (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K) :
    IsCompact (K.extremePoints ℝ) ∧ IsCompact (lineSet K) ∧
    ContinuousOn (fun x : V × V => join K x.1 x.2)
      {x | x.1 ∈ K.extremePoints ℝ ∧ x.2 ∈ K.extremePoints ℝ ∧ x.1 ≠ x.2} ∧
    ContinuousOn (fun x : NonemptyCompacts V × NonemptyCompacts V => meet (x.1 : Set V) x.2)
      {x | IsLineFace K (x.1 : Set V) ∧ IsLineFace K (x.2 : Set V) ∧ x.1 ≠ x.2} ∧
    intrinsicFrontier ℝ K = ⋃₀ {L | IsLineFace K L} ∧
    ∃ d : ℕ, 1 ≤ d ∧ finrank ℝ (vectorSpan ℝ K) = 3 * d + 2 ∧
      ∀ L, IsLineFace K L → intrinsicFrontier ℝ L = L ∩ K.extremePoints ℝ ∧
        finrank ℝ (vectorSpan ℝ L) = d + 1 ∧
        Nonempty (intrinsicFrontier ℝ L ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  have hA := hP.lineAxioms
  obtain ⟨d, hd1, hd, hN⟩ := finrank_eq_three_mul_add_two hK hcv hP
  refine ⟨(compactExt hK hcv hA).2, (compactLines hK hcv hA).2, joinContinuous hK hcv hA,
    meetContinuous hK hcv hA, (strictLines hK hcv hP).1, d, hd1, hN, fun L hL => ?_⟩
  refine ⟨(lineFace_frontier hK hcv hP hL).1, hd L hL, ?_⟩
  obtain ⟨e⟩ := lineSphere hK hL
  rw [hd L hL] at e
  exact ⟨e⟩

/-- Theorem 2.4 in the coordinate spaces `U N` of the statements: `adim K = 3d + 2` and every line
face has `adim L = d + 1`, `d ≥ 1`. -/
theorem planeTopology_adim {N : ℕ} {K : Set (ProjectiveFacesTargets.U N)} (hK : IsCompact K)
    (hcv : Convex ℝ K) (hP : PlaneFaces K) :
    ∃ d : ℕ, 1 ≤ d ∧ ProjectiveFacesTargets.adim K = 3 * d + 2 ∧
      ∀ L, IsLineFace K L → ProjectiveFacesTargets.adim L = d + 1 := by
  obtain ⟨d, hd1, hd, hN⟩ := finrank_eq_three_mul_add_two hK hcv hP
  exact ⟨d, hd1, hN, hd⟩

end ProjectiveFaces.PlaneTopology
