module

public import ProjectiveFaces.Homogeneous.Lift
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Affine maps and linear maps of lifts

An affine map `A : V → W` lifts to the linear map `(t, v) ↦ (t, A₀ v + t • A 0)` of `ℝ × V` to
`ℝ × W`, where `A₀` is the linear part of `A`. It preserves the height `t`, sends `(1, x)` to
`(1, A x)` and maps the cone `C(K)` onto `C(A '' K)`. Conversely every height-preserving linear map
of lifts is the lift of exactly one affine map.
-/

@[expose] public section

namespace ProjectiveFaces.Homogeneous

open Set

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The linear map of lifts induced by an affine map: `(t, v) ↦ (t, A₀ v + t • A 0)`. -/
def liftAffine (A : V →ᵃ[ℝ] W) : ℝ × V →ₗ[ℝ] ℝ × W :=
  (LinearMap.fst ℝ ℝ V).prod
    (A.linear ∘ₗ LinearMap.snd ℝ ℝ V + (LinearMap.fst ℝ ℝ V).smulRight (A 0))

@[simp] theorem liftAffine_apply (A : V →ᵃ[ℝ] W) (p : ℝ × V) :
    liftAffine A p = (p.1, A.linear p.2 + p.1 • A 0) := rfl

/-- The lift of an affine map preserves height. -/
@[simp] theorem liftAffine_fst (A : V →ᵃ[ℝ] W) (p : ℝ × V) : (liftAffine A p).1 = p.1 := rfl

/-- **`affineHullTransport`.** The lift of `A` sends `(1, x)` to `(1, A x)`. -/
theorem affineHullTransport (A : V →ᵃ[ℝ] W) (x : V) : liftAffine A (liftPt x) = liftPt (A x) := by
  have h := A.map_vadd (0 : V) x
  simp only [vadd_eq_add, add_zero] at h
  simp [liftPt, h]

/-- The lift of `A` maps the cone `C(K)` onto `C(A '' K)`. -/
theorem liftCone_map (A : V →ᵃ[ℝ] W) (K : Set V) :
    (liftCone K).map (liftAffine A) = liftCone (A '' K) := by
  unfold liftCone PointedCone.map PointedCone.hull
  rw [Submodule.map_span]
  congr 1
  ext p
  simp only [mem_image, LinearMap.coe_restrictScalars, exists_exists_and_eq_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (affineHullTransport A x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, affineHullTransport A x⟩

/-- **`affineBack`.** A linear map of lifts that preserves height is the lift of exactly one affine
map. -/
theorem affineBack (L : ℝ × V →ₗ[ℝ] ℝ × W) (hL : ∀ p, (L p).1 = p.1) :
    ∃! A : V →ᵃ[ℝ] W, liftAffine A = L := by
  let A : V →ᵃ[ℝ] W :=
    { toFun := fun x => (L (liftPt x)).2
      linear := (LinearMap.snd ℝ ℝ W) ∘ₗ L ∘ₗ LinearMap.inr ℝ ℝ V
      map_vadd' := by
        intro x v
        have : liftPt (v +ᵥ x) = LinearMap.inr ℝ ℝ V v + liftPt x := by
          ext <;> simp [liftPt]
        show (L (liftPt (v +ᵥ x))).2 = (L (LinearMap.inr ℝ ℝ V v)).2 + (L (liftPt x)).2
        rw [this, map_add]
        rfl }
  have hA0 : A 0 = (L (1, 0)).2 := rfl
  refine ⟨A, ?_, ?_⟩
  · apply LinearMap.ext
    rintro ⟨t, v⟩
    have hdec : ((t, v) : ℝ × V) = LinearMap.inr ℝ ℝ V v + t • ((1, 0) : ℝ × V) := by
      ext <;> simp
    rw [liftAffine_apply]
    ext
    · simp [hL]
    · show A.linear v + t • A 0 = (L (t, v)).2
      rw [hdec, map_add, map_smul, Prod.snd_add, Prod.smul_snd, hA0]
      rfl
  · intro B hB
    ext x
    have h1 := affineHullTransport B x
    rw [hB] at h1
    show B x = (L (liftPt x)).2
    rw [h1]
    rfl

end ProjectiveFaces.Homogeneous
