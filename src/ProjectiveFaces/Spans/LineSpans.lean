module

public import ProjectiveFaces.Spans.Directions
public import ProjectiveFaces.Homogeneous.Lift
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Lifted spans of two line faces

**Lemma 3.1.** In a projective plane of faces, the lifted linear spans of two distinct line faces
`L`, `L'` through the extreme point `p` meet exactly in the line `ℝ (1, p)`. With the dimension
`dim K = 3d + 2` of Theorem 2.4 this gives the counts used for projections: the lifted spans have
dimensions `3d + 3` for `K`, `d + 2` for each line face, and `2d + 3` for the sum of the two line
spans. The setting is that of D. Labardini-Fragoso, M. Neumann-Coto, M. Takane, *Cones and convex
bodies with modular face lattices*, Proc. Amer. Math. Soc. 140 (2012), 4337–4350.

The lifted span of `L` is `ℝ (1, p) ⊕ ({0} × vectorSpan L)` (`span_liftPt_eq_sup`), so the
statement reduces to `vectorSpan L ⊓ vectorSpan L' = ⊥` (`vectorSpan_inf_eq_bot`).
-/

@[expose] public section

namespace ProjectiveFaces.Spans

open Set Module
open ProjectiveFaces.Incidence (IsFaceOf IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines
open ProjectiveFaces.Homogeneous (liftPt span_liftPt_eq_sup lift_span)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

/-- **Lemma 3.1.** The lifted spans of two distinct line faces through `p` meet in `ℝ (1, p)`;
the lifted spans of `K`, of each line face and of the two line faces together have dimensions
`3d + 3`, `d + 2` and `2d + 3`, where `dim K = 3d + 2`. -/
theorem lineSpanMeet (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K) {L L' : Set V}
    (hL : IsLineFace K L) (hL' : IsLineFace K L') (hne : L ≠ L') {p : V} (hpL : p ∈ L)
    (hpL' : p ∈ L') :
    Submodule.span ℝ (liftPt '' L) ⊓ Submodule.span ℝ (liftPt '' L') =
      Submodule.span ℝ {liftPt p} ∧
    ∃ d : ℕ, 1 ≤ d ∧ finrank ℝ (vectorSpan ℝ K) = 3 * d + 2 ∧
      finrank ℝ (Submodule.span ℝ (liftPt '' K)) = 3 * d + 3 ∧
      finrank ℝ (Submodule.span ℝ (liftPt '' L)) = d + 2 ∧
      finrank ℝ (Submodule.span ℝ (liftPt '' L')) = d + 2 ∧
      finrank ℝ ((Submodule.span ℝ (liftPt '' L) ⊔ Submodule.span ℝ (liftPt '' L') :
        Submodule ℝ (ℝ × V))) = 2 * d + 3 := by
  have hbot := vectorSpan_inf_eq_bot hK hcv hP hL hL' hne
  have hmeet : Submodule.span ℝ (liftPt '' L) ⊓ Submodule.span ℝ (liftPt '' L') =
      Submodule.span ℝ {liftPt p} := by
    rw [span_liftPt_eq_sup hpL, span_liftPt_eq_sup hpL']
    refine le_antisymm ?_ (le_inf le_sup_left le_sup_left)
    intro w hw
    obtain ⟨hw₁, hw₂⟩ := Submodule.mem_inf.mp hw
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hw₁
    obtain ⟨y', hy', z', hz', e⟩ := Submodule.mem_sup.mp hw₂
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy'
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hz
    obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.mp hz'
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp [liftPt] at e1 e2
    subst e1
    have huu : u' = u := add_left_cancel e2
    subst huu
    have : u' ∈ vectorSpan ℝ L ⊓ vectorSpan ℝ L' := Submodule.mem_inf.mpr ⟨hu, hu'⟩
    rw [hbot, Submodule.mem_bot] at this
    subst this
    refine Submodule.add_mem _ (Submodule.smul_mem _ b (Submodule.mem_span_singleton_self _)) ?_
    exact Submodule.zero_mem (ℝ ∙ liftPt p)
  obtain ⟨d, hd1, hd, hN⟩ := ProjectiveFaces.PlaneTopology.finrank_eq_three_mul_add_two hK hcv hP
  have hsL : finrank ℝ (Submodule.span ℝ (liftPt '' L)) = d + 2 := by
    rw [lift_span ⟨p, hpL⟩, hd L hL]
  have hsL' : finrank ℝ (Submodule.span ℝ (liftPt '' L')) = d + 2 := by
    rw [lift_span ⟨p, hpL'⟩, hd L' hL']
  have hp1 : finrank ℝ (Submodule.span ℝ {liftPt p}) = 1 :=
    finrank_span_singleton (fun h => by simpa [liftPt] using congrArg Prod.fst h)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ (liftPt '' L))
    (Submodule.span ℝ (liftPt '' L'))
  rw [hmeet, hp1, hsL, hsL'] at hsum
  refine ⟨hmeet, d, hd1, hN, ?_, hsL, hsL', by omega⟩
  rw [lift_span ((lf_nonempty hL).mono (lf_subset hL)), hN]

/-- **Lemma 3.1** in the coordinate spaces `U N` of the statements, with the lifted spans
`liftSpan`. -/
theorem lineSpanMeet_liftSpan {N : ℕ} {K : Set (ProjectiveFacesTargets.U N)} (hK : IsCompact K)
    (hcv : Convex ℝ K) (hP : PlaneFaces K) {L L' : Set (ProjectiveFacesTargets.U N)}
    (hL : IsLineFace K L) (hL' : IsLineFace K L') (hne : L ≠ L') {p : ProjectiveFacesTargets.U N}
    (hpL : p ∈ L) (hpL' : p ∈ L') :
    ProjectiveFacesTargets.liftSpan L ⊓ ProjectiveFacesTargets.liftSpan L' =
      Submodule.span ℝ {ProjectiveFacesTargets.lift p} ∧
    ∃ d : ℕ, 1 ≤ d ∧ ProjectiveFacesTargets.adim K = 3 * d + 2 ∧
      finrank ℝ (ProjectiveFacesTargets.liftSpan K) = 3 * d + 3 ∧
      finrank ℝ (ProjectiveFacesTargets.liftSpan L) = d + 2 ∧
      finrank ℝ (ProjectiveFacesTargets.liftSpan L') = d + 2 ∧
      finrank ℝ ((ProjectiveFacesTargets.liftSpan L ⊔ ProjectiveFacesTargets.liftSpan L' :
        Submodule ℝ (ℝ × ProjectiveFacesTargets.U N))) = 2 * d + 3 :=
  lineSpanMeet hK hcv hP hL hL' hne hpL hpL'

end ProjectiveFaces.Spans
