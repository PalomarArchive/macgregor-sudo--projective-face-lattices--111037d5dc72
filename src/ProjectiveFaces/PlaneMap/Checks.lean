module

public import ProjectiveFaces.PlaneMap.Main
public import ProjectiveFaces.Triangle.Checks

/-!
# Checks for Theorem 4.5

Non-vacuity: the hypotheses of `triangleConeEquiv` hold for the real model `St₃(ℝ)` in
coordinates (`ProjectiveFaces.Triangle.Checks.hyps_satisfiable`); the cone equivalence then
separates the lifted vertex `(1, e₁)`, which lies in the cone and has nonzero image, from its
negative, which lies in neither cone. Junk values: the statement has no division; the dimension
`d` is tied to the side spaces (`finrank Z = d`) and is one of `1, 2, 4, 8` (`Allowed 3 d`).
-/

@[expose] public section

namespace ProjectiveFaces.PlaneMap.Checks

open Set
open ProjectiveFacesTargets (Mat PosCone U)
open ProjectiveFaces.ModelFaces ProjectiveFaces.Herm
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence (IsLineFace PlaneFaces)
open ProjectiveFaces.Projection
open ProjectiveFaces.Triangle

example : ∃ (K : Set (U matDim)) (h : Set (U matDim) → (ℝ × U matDim →ₗ[ℝ] ℝ))
    (e : Fin 3 → U matDim) (d : ℕ) (Φ : spanLift K ≃ₗ[ℝ] hermSub 3 d) (v : spanLift K),
    IsTriangle K e ∧ (v : ℝ × U matDim) ∈ liftCone K ∧ (Φ v : Mat 3) ∈ PosCone 3 d ∧
      Φ v ≠ 0 ∧ ((-v : spanLift K) : ℝ × U matDim) ∉ liftCone K ∧
      (Φ (-v) : Mat 3) ∉ PosCone 3 d := by
  obtain ⟨K, h, e, hK, hcv, hP, hh, hT⟩ := ProjectiveFaces.Triangle.Checks.hyps_satisfiable
  obtain ⟨d, -, -, -, -, -, Φ, -, -, -, -, hcone⟩ := triangleConeEquiv hK hcv hP hh hT
  have hv : liftPt (e 0) ∈ spanLift K := Submodule.subset_span ⟨e 0, (hT.1 0).1, rfl⟩
  let v : spanLift K := ⟨liftPt (e 0), hv⟩
  have hin : (v : ℝ × U matDim) ∈ liftCone K := liftPt_mem_liftCone (hT.1 0).1
  have hout : ((-v : spanLift K) : ℝ × U matDim) ∉ liftCone K := by
    intro hm
    rcases (mem_liftCone hcv).1 hm with h0 | ⟨t, ht, x, -, hx⟩
    · have := congrArg Prod.fst h0
      simp [v, liftPt] at this
    · have := congrArg Prod.fst hx
      simp [v, liftPt] at this
      linarith
  refine ⟨K, h, e, d, Φ, v, hT, hin, (hcone v).1 hin, fun h0 => ?_, hout,
    fun hm => hout ((hcone _).2 hm)⟩
  have : v = 0 := Φ.injective (by rw [h0, map_zero])
  have := congrArg (fun w : spanLift K => (w : ℝ × U matDim).1) this
  simp [v, liftPt] at this

end ProjectiveFaces.PlaneMap.Checks
