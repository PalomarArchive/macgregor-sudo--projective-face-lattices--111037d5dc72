module

public import ProjectiveFaces.Topology.OpenMaps
public import ProjectiveFaces.Topology.RelativeSphere
public import ProjectiveFaces.Topology.SphereRetraction
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Non-vacuity checks for the topology results

Each main statement is instantiated with concrete data satisfying all hypotheses, and the
dimension conventions are checked on examples (no declarations are added here).
-/

@[expose] public section

namespace ProjectiveFaces.Topology

open Module Metric Set

/-! `openInEqualDim`: the identity of `ℝ` on the open interval `(0, 1)`. -/
example : IsOpen ((id : ℝ → ℝ) '' Ioo 0 1) ∧ Topology.IsOpenEmbedding ((Ioo (0 : ℝ) 1).domRestrict id) :=
  openInEqualDim rfl isOpen_Ioo continuousOn_id (injOn_id _)

/-! `openInEqualDim` between different spaces of the same dimension: `ℝ → EuclideanSpace ℝ (Fin 1)`. -/
example (e : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1)) : IsOpen ((e : ℝ → EuclideanSpace ℝ (Fin 1)) '' Ioo 0 1) :=
  (openInEqualDim (by simp) isOpen_Ioo e.continuous.continuousOn e.injective.injOn).1

/-! `openInEqualDim_range`: the inclusion of the open unit ball. -/
example : IsOpen (Set.range (Subtype.val : ball (0 : ℝ) 1 → ℝ)) :=
  (openInEqualDim_range rfl isOpen_ball continuous_subtype_val Subtype.val_injective).1

/-! `chartDimLe` has content: no continuous injection `ℝ² → ℝ` on any nonempty open set. -/
example {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hne : U.Nonempty)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : ContinuousOn f U) : ¬ Set.InjOn f U := by
  intro hinj
  have := chartDimLe hU hne hf hinj
  simp at this

/-! `chartDimEq`: hypotheses are satisfied by the identity homeomorphism of an open ball. -/
example : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) :=
  chartDimEq (U := ball 0 1) (V := ball 0 1) isOpen_ball isOpen_ball
    ⟨0, mem_ball_self one_pos⟩ (Homeomorph.refl _)

/-! `relativeSphere`: hypotheses satisfied by the closed unit disc, whose affine dimension is
computed correctly as `2` (so the statement gives the circle). -/
example : Nonempty (intrinsicFrontier ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ
      (affineSpan ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).direction))) 1) :=
  relativeSphere (isCompact_closedBall _ _) (convex_closedBall _ _)

example : finrank ℝ (affineSpan ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).direction = 2 := by
  have hint : (interior (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).Nonempty := by
    rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩
  rw [affineSpan_eq_top_of_nonempty_interior
    (hint.mono (interior_mono (subset_convexHull ℝ _))),
    AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]

/-! A segment in the plane has affine dimension one: its relative boundary is the two-point
sphere `S⁰`, although its frontier in the plane is the whole segment. -/
example : Nonempty (intrinsicFrontier ℝ (segment ℝ (0 : EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single 0 1)) ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ (affineSpan ℝ (segment ℝ
      (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 1))).direction))) 1) :=
  relativeSphere (by rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop))
    (convex_segment _ _)

/-! `sphereNoContraction` and `sphereNoRetraction` in the plane; by contrast the closed disc is
contractible, so the statement distinguishes the sphere from the ball. -/
example : ¬ ContractibleSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := sphereNoContraction

example : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩

example : ¬ ∃ r : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
    Continuous r ∧ ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      r ⟨x, sphere_subset_closedBall x.2⟩ = x := sphereNoRetraction

end ProjectiveFaces.Topology
