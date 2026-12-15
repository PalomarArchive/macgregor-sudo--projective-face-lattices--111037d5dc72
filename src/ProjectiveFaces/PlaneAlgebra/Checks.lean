module

public import ProjectiveFaces.PlaneAlgebra.Main
public import ProjectiveFaces.Triangle.Checks

/-!
# Checks for the full form of Theorem 4.5

Non-vacuity: the hypotheses of `triangleAlgebra` hold for the real model `St₃(ℝ)` in coordinates
(`ProjectiveFaces.Triangle.Checks.hyps_satisfiable`), unit vectors `x₀`, `y₀` exist there, and the
conclusion then gives a nonzero `z = S x₀ ∈ Z` sent to the unit of `coef d`. Junk values: the
statement has no division or subtraction of naturals; `d` is tied to `finrank Z` and is one of
`1, 2, 4, 8` (`Allowed 3 d`); the universally quantified unit vectors exist because the side
spaces are nonzero and the forms positive definite (used below).
-/

@[expose] public section

namespace ProjectiveFaces.PlaneAlgebra.Checks

open Set
open ProjectiveFacesTargets (Coef Mat PosCone U Allowed coef)
open ProjectiveFaces.ModelFaces ProjectiveFaces.Herm ProjectiveFaces.Scalar
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Projection ProjectiveFaces.Triangle ProjectiveFaces.Norm
open ProjectiveFaces.PlaneMap

example : ∃ (K : Set (U matDim)) (h : Set (U matDim) → (ℝ × U matDim →ₗ[ℝ] ℝ))
    (e : Fin 3 → U matDim) (d : ℕ) (F : sideSpace K h e 2 →ₗ[ℝ] Coef) (z : sideSpace K h e 2),
    IsTriangle K e ∧ Allowed 3 d ∧ Function.Injective F ∧ range F = coef d ∧ z ≠ 0 ∧
      F z = cone := by
  obtain ⟨K, h, e, hK, hcv, hP, hh, hT⟩ := ProjectiveFaces.Triangle.Checks.hyps_satisfiable
  obtain ⟨QX, QY, QZ, μ, hXp, hYp, -, -, -, -, -, -, -, -, -, -, hall⟩ :=
    triangleAlgebra hK hcv hP hh hT
  obtain ⟨x₁, hx₁⟩ := exists_ne_zero_sideSpace hK hcv hP hh hT 1
  obtain ⟨y₁, hy₁⟩ := exists_ne_zero_sideSpace hK hcv hP hh hT 0
  obtain ⟨x₀, hx₀⟩ := exists_unit QX hXp hx₁
  obtain ⟨y₀, hy₀⟩ := exists_unit QY hYp hy₁
  obtain ⟨d, hA, -, F, S, -, -, -, -, hSq, -, hFi, hFr, -, hF1, -⟩ := hall x₀ y₀ hx₀ hy₀
  refine ⟨K, h, e, d, F, S x₀, hT, hA, hFi, hFr, fun h0 => ?_, hF1⟩
  have := hSq x₀
  rw [h0, map_zero, hx₀] at this
  exact zero_ne_one this

end ProjectiveFaces.PlaneAlgebra.Checks
