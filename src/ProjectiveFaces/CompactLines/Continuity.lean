module

public import ProjectiveFaces.CompactLines.Compact

/-!
# Continuity of join, meet and the containing line

Let `K` be a compact convex set in a finite-dimensional real normed space satisfying
`LineAxioms K` (in particular any `K` whose faces form a projective plane). Line faces are points
of `NonemptyCompacts V` with the Hausdorff metric. Then:

* `joinContinuous`: the line face through two distinct extreme points depends continuously on
  the pair;
* `meetContinuous`: the common point of two distinct line faces depends continuously on the pair;
* `containingLineContinuous`: the unique line face through a relative boundary point that is not
  extreme depends continuously on the point.

Each follows from compactness (`compactLines`, `compactExt`) and uniqueness: every cluster value
has the defining incidence property, which determines it. The argument adapts
D. Labardini-Fragoso, M. Neumann-Coto, M. Takane, *Cones and convex bodies with modular face lattices*, Lemmas 4–5.
-/

@[expose] public section

namespace ProjectiveFaces.CompactLines

open Set Filter Topology TopologicalSpace
open ProjectiveFaces.Incidence (IsLineFace)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

/-- **Continuity of join.** The map `(p, q) ↦ join K p q`, the line face through `p` and `q`, is
continuous on pairs of distinct extreme points of `K`. -/
theorem joinContinuous (hK : IsCompact K) (hcv : Convex ℝ K) (hA : LineAxioms K) :
    ContinuousOn (fun x : V × V => join K x.1 x.2)
      {x | x.1 ∈ K.extremePoints ℝ ∧ x.2 ∈ K.extremePoints ℝ ∧ x.1 ≠ x.2} := by
  intro x hx
  have hev : ∀ᶠ a in 𝓝[{x : V × V | x.1 ∈ K.extremePoints ℝ ∧ x.2 ∈ K.extremePoints ℝ ∧
      x.1 ≠ x.2}] x, IsLineFace K (join K a.1 a.2 : Set V) ∧ a.1 ∈ join K a.1 a.2 ∧
        a.2 ∈ join K a.1 a.2 :=
    eventually_nhdsWithin_of_forall fun a ha => join_spec hK hA ha.1 ha.2.1 ha.2.2
  refine (compactLines hK hcv hA).2.tendsto_nhds_of_unique_mapClusterPt
    (hev.mono fun _ h => h.1) fun C hC hcl => ?_
  have h1 : x.1 ∈ C := mem_of_mapClusterPt hcl
    ((continuous_fst.tendsto x).mono_left nhdsWithin_le_nhds) (hev.mono fun _ h => h.2.1)
  have h2 : x.2 ∈ C := mem_of_mapClusterPt hcl
    ((continuous_snd.tendsto x).mono_left nhdsWithin_le_nhds) (hev.mono fun _ h => h.2.2)
  exact NonemptyCompacts.ext (eq_join hK hA hx.1 hx.2.1 hx.2.2 hC h1 h2)

/-- **Continuity of meet.** The map `(L, L') ↦ meet L L'`, the common point of two line faces, is
continuous on pairs of distinct line faces. -/
theorem meetContinuous (hK : IsCompact K) (hcv : Convex ℝ K) (hA : LineAxioms K) :
    ContinuousOn (fun x : NonemptyCompacts V × NonemptyCompacts V => meet (x.1 : Set V) x.2)
      {x | IsLineFace K (x.1 : Set V) ∧ IsLineFace K (x.2 : Set V) ∧ x.1 ≠ x.2} := by
  intro x hx
  have hne : ∀ y : NonemptyCompacts V × NonemptyCompacts V, y.1 ≠ y.2 →
      (y.1 : Set V) ≠ y.2 := fun y h e => h (NonemptyCompacts.ext e)
  have hev : ∀ᶠ a in 𝓝[{x : NonemptyCompacts V × NonemptyCompacts V | IsLineFace K (x.1 : Set V) ∧
      IsLineFace K (x.2 : Set V) ∧ x.1 ≠ x.2}] x,
      (a.1 : Set V) ∩ a.2 = {meet (a.1 : Set V) a.2} ∧
        meet (a.1 : Set V) a.2 ∈ K.extremePoints ℝ :=
    eventually_nhdsWithin_of_forall fun a ha => meet_spec hA ha.1 ha.2.1 (hne a ha.2.2)
  have hmem : ∀ᶠ a in 𝓝[{x : NonemptyCompacts V × NonemptyCompacts V | IsLineFace K (x.1 : Set V) ∧
      IsLineFace K (x.2 : Set V) ∧ x.1 ≠ x.2}] x,
      meet (a.1 : Set V) a.2 ∈ (a.1 : Set V) ∩ a.2 :=
    hev.mono fun a h => by rw [h.1]; exact mem_singleton _
  refine (compactExt hK hcv hA).2.tendsto_nhds_of_unique_mapClusterPt
    (hev.mono fun _ h => h.2) fun z _ hcl => ?_
  have h1 : z ∈ x.1 := mem_of_tendsto_of_mapClusterPt (f := fun a => a.1)
    ((continuous_fst.tendsto x).mono_left nhdsWithin_le_nhds) hcl (hmem.mono fun _ h => h.1)
  have h2 : z ∈ x.2 := mem_of_tendsto_of_mapClusterPt (f := fun a => a.2)
    ((continuous_snd.tendsto x).mono_left nhdsWithin_le_nhds) hcl (hmem.mono fun _ h => h.2)
  have h12 : z ∈ (x.1 : Set V) ∩ x.2 := ⟨h1, h2⟩
  rw [(meet_spec hA hx.1 hx.2.1 (hne x hx.2.2)).1] at h12
  exact h12

/-- **Continuity of the containing line.** A relative boundary point of `K` that is not extreme
lies in exactly one line face (`containingLine_spec`), and the map `x ↦ containingLine K x` is
continuous on the set of such points. -/
theorem containingLineContinuous (hK : IsCompact K) (hcv : Convex ℝ K) (hA : LineAxioms K) :
    ContinuousOn (containingLine K) (intrinsicFrontier ℝ K \ K.extremePoints ℝ) := by
  intro x hx
  have hev : ∀ᶠ a in 𝓝[intrinsicFrontier ℝ K \ K.extremePoints ℝ] x,
      IsLineFace K (containingLine K a : Set V) ∧ a ∈ containingLine K a :=
    eventually_nhdsWithin_of_forall fun a ha =>
      (containingLine_spec hK hcv hA ha.1 ha.2).imp id fun h => h.1
  refine (compactLines hK hcv hA).2.tendsto_nhds_of_unique_mapClusterPt
    (hev.mono fun _ h => h.1) fun C hC hcl => ?_
  have h1 : x ∈ C := mem_of_mapClusterPt hcl nhdsWithin_le_nhds (hev.mono fun _ h => h.2)
  exact NonemptyCompacts.ext ((containingLine_spec hK hcv hA hx.1 hx.2).2.2 C hC h1)

end ProjectiveFaces.CompactLines
