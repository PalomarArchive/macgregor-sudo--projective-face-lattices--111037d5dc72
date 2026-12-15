module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The relative boundary of a compact convex set is a sphere

For a compact convex set `K` in a finite-dimensional real normed space, of affine dimension `k`
(the dimension of the direction of its affine span), the relative boundary
`intrinsicFrontier ℝ K` is homeomorphic to the unit sphere of `ℝᵏ`.  This is the classical radial
projection argument; see R. T. Rockafellar, *Convex Analysis*, and the gauge rescaling
homeomorphism `exists_homeomorph_image_interior_closure_frontier_eq_unitBall` in Mathlib.  For
`k = 0` (a point, or the empty set) both sides are empty.
-/

@[expose] public section

namespace ProjectiveFaces.Topology

open Module Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem isEmpty_sphere_of_eq_zero {k : ℕ} (hk : k = 0) :
    IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin k)) 1) := by
  subst hk
  refine ⟨fun x => ?_⟩
  have h1 : ‖(x : EuclideanSpace ℝ (Fin 0))‖ = 1 := by simp
  have h0 : (x : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

/-- An affine subspace through `a`, with direction of dimension `k`, is homeomorphic to `ℝᵏ`. -/
private noncomputable def affineChart (A : AffineSubspace ℝ E) {a : E} (ha : a ∈ A) :
    A ≃ₜ EuclideanSpace ℝ (Fin (finrank ℝ A.direction)) :=
  let T : A.direction ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ A.direction)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  { toFun := fun p => T ⟨(p : E) - a, by
      simpa [vsub_eq_sub] using A.vsub_mem_direction p.2 ha⟩
    invFun := fun w => ⟨((T.symm w : A.direction) : E) + a, by
      simpa [vadd_eq_add] using A.vadd_mem_of_mem_direction (T.symm w).2 ha⟩
    left_inv := by
      intro p
      ext
      simp
    right_inv := by
      intro w
      simp
    continuous_toFun := by
      refine T.continuous.comp ?_
      exact ((continuous_subtype_val).sub continuous_const).subtype_mk _
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_subtype_val.comp T.symm.continuous).add continuous_const }

private theorem affineChart_symm_apply (A : AffineSubspace ℝ E) {a : E} (ha : a ∈ A)
    (w : EuclideanSpace ℝ (Fin (finrank ℝ A.direction))) :
    (((affineChart A ha).symm w : A) : E) =
      (((ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm :
        A.direction ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ A.direction))).symm w :
          A.direction) : E) + a := rfl

private theorem affineChart_symm_affine (A : AffineSubspace ℝ E) {a : E} (ha : a ∈ A)
    (x y : EuclideanSpace ℝ (Fin (finrank ℝ A.direction))) (s t : ℝ) (hst : s + t = 1) :
    (((affineChart A ha).symm (s • x + t • y) : A) : E) =
      s • (((affineChart A ha).symm x : A) : E) + t • (((affineChart A ha).symm y : A) : E) := by
  rw [affineChart_symm_apply, affineChart_symm_apply, affineChart_symm_apply]
  simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul]
  obtain rfl : t = 1 - s := by linarith
  module

/-- **Relative boundary of a compact convex set.** If `K` is a compact convex subset of a
finite-dimensional real normed space and `k` is the dimension of the direction of its affine span
(its affine dimension), then the relative boundary `intrinsicFrontier ℝ K` is homeomorphic to the
unit sphere of `ℝᵏ = EuclideanSpace ℝ (Fin k)`.  For `k ≥ 1` this is the sphere `Sᵏ⁻¹`; for
`k = 0` both sides are empty. -/
theorem relativeSphere {K : Set E} (hKc : IsCompact K) (hKv : Convex ℝ K) :
    Nonempty (intrinsicFrontier ℝ K ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ (affineSpan ℝ K).direction))) 1) := by
  rcases K.eq_empty_or_nonempty with hK | ⟨a, ha⟩
  · have hk : finrank ℝ (affineSpan ℝ K).direction = 0 := by
      subst hK
      simp
    have := isEmpty_sphere_of_eq_zero hk
    have : IsEmpty (intrinsicFrontier ℝ K) := by
      subst hK
      simp
    exact ⟨Homeomorph.empty⟩
  set A := affineSpan ℝ K with hA
  set k := finrank ℝ A.direction
  have haA : a ∈ A := subset_affineSpan ℝ K ha
  let Φ : A ≃ₜ EuclideanSpace ℝ (Fin k) := affineChart A haA
  let S : Set A := (↑) ⁻¹' K
  let S' : Set (EuclideanSpace ℝ (Fin k)) := Φ '' S
  let θ : EuclideanSpace ℝ (Fin k) → E := fun w => ((Φ.symm w : A) : E)
  have hθ_cont : Continuous θ := continuous_subtype_val.comp Φ.symm.continuous
  have hθ_inj : Function.Injective θ := fun x y hxy =>
    Φ.symm.injective (Subtype.ext hxy)
  have hmemS' : ∀ w, w ∈ S' ↔ θ w ∈ K := by
    intro w
    constructor
    · rintro ⟨p, hp, rfl⟩
      simp only [θ, Homeomorph.symm_apply_apply]
      exact hp
    · intro hw
      exact ⟨Φ.symm w, hw, by simp⟩
  -- convexity of `S'`: `θ` is an affine map
  have hθ_aff : ∀ (x y : EuclideanSpace ℝ (Fin k)) (s t : ℝ), s + t = 1 →
      θ (s • x + t • y) = s • θ x + t • θ y := by
    intro x y s t hst
    exact affineChart_symm_affine A haA x y s t hst
  have hS'conv : Convex ℝ S' := by
    intro x hx y hy s t hs ht hst
    rw [hmemS'] at hx hy ⊢
    rw [hθ_aff x y s t hst]
    exact hKv hx hy hs ht hst
  -- compactness of `S'`
  have hAclosed : IsClosed (A : Set E) := AffineSubspace.isClosed_of_finiteDimensional A
  have hScompact : IsCompact S :=
    hAclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hKc
  have hS'compact : IsCompact S' := hScompact.image Φ.continuous
  -- nonempty interior of `S'`
  have hSint : (interior S).Nonempty := by
    obtain ⟨z, hz⟩ := Set.Nonempty.intrinsicInterior hKv ⟨a, ha⟩
    obtain ⟨p, hp, -⟩ := hz
    exact ⟨p, hp⟩
  have hS'int : (interior S').Nonempty := by
    rw [← Φ.image_interior]
    exact hSint.image _
  obtain ⟨h, -, -, hfr⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hS'conv hS'int
      hS'compact.isBounded
  -- the relative boundary is the image of `frontier S'` under `θ`
  have hIF : intrinsicFrontier ℝ K = θ '' frontier S' := by
    have h1 : frontier S' = Φ '' frontier S := (Φ.image_frontier S).symm
    rw [h1, Set.image_image]
    have h2 : (fun p => θ (Φ p)) = ((↑) : A → E) := by
      funext p
      simp [θ]
    rw [h2]
    rfl
  -- the homeomorphism, built from the sphere
  let g : sphere (0 : EuclideanSpace ℝ (Fin k)) 1 → intrinsicFrontier ℝ K := fun y =>
    ⟨θ (h.symm y), by
      rw [hIF]
      refine ⟨h.symm y, ?_, rfl⟩
      have : (y : EuclideanSpace ℝ (Fin k)) ∈ h '' frontier S' := by rw [hfr]; exact y.2
      obtain ⟨w, hw, hwy⟩ := this
      rw [← hwy, Homeomorph.symm_apply_apply]
      exact hw⟩
  have hg_cont : Continuous g :=
    (hθ_cont.comp (h.symm.continuous.comp continuous_subtype_val)).subtype_mk _
  have hg_bij : Function.Bijective g := by
    constructor
    · intro x y hxy
      have := congrArg Subtype.val hxy
      exact Subtype.ext (h.symm.injective (hθ_inj this))
    · rintro ⟨z, hz⟩
      rw [hIF] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      have hmem : h w ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := by
        rw [← hfr]
        exact ⟨w, hw, rfl⟩
      exact ⟨⟨h w, hmem⟩, by simp [g]⟩
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact ⟨(hg_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg_bij)).symm⟩

end ProjectiveFaces.Topology
