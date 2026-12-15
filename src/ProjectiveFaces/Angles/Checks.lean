module

public import ProjectiveFaces.Angles.Main
public import ProjectiveFaces.Triangle.Checks

/-!
# Checks for the corollary after Proposition 4.3

Non-vacuity: the hypotheses of `perspectivityAngle` (compact convex body with faces forming a
projective plane, exposing family, triangle) hold for the real model `St₃(ℝ)` in coordinates
(`ProjectiveFaces.Triangle.Checks.hyps_satisfiable`); the side space `X` has a nonzero vector and
the chart supplies its point `σ` of `L₁₃`, so the chain hypotheses are met with `s = t`. The
algebraic statement `angleFormulas` is also exercised on `X = Y = Z = ℝ` with `μ` the product.

Junk values: `ρ = √(q_X(t)/q_X(s))` divides by `q_X(s)`, so `s ≠ 0` is assumed (positive
definiteness then gives `q_X(s) > 0`); the exponent `1/d` and the quotient `tr R / d` would be
junk at `d = 0`, but `d = dim Y ≥ 1` for a triangle (`finrank_sideSpace`), which the proof of
`perspectivityAngle` uses; in `angleFormulas` the `1/d` clause carries the hypothesis `0 < d`.
`chainLift` composes projections that are junk (zero) when a line face meets the centre; the
statement only uses it for `σ ≠ e 0`, `t ≠ 0`, where the line faces miss the centres
(`lineB_spec`, `ne_e2_of_chart`).
-/

@[expose] public section

namespace ProjectiveFaces.Angles.Checks

open Set Module QuadraticMap
open ProjectiveFacesTargets ProjectiveFaces.ModelFaces
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Projection
open ProjectiveFaces.Triangle

/-- On `St₃(ℝ)`, for a nonzero side vector `s` and its point `σ` of `L₁₃`, the corollary gives
the lift of the chain with `s = t`, acting on `Y` by a linear map, with `ρ = 1`. -/
example : ∃ (K : Set (U matDim)) (h : Set (U matDim) → (ℝ × U matDim →ₗ[ℝ] ℝ))
    (e : Fin 3 → U matDim) (σ : U matDim) (A : sideSpace K h e 0 →ₗ[ℝ] sideSpace K h e 0),
    IsTriangle K e ∧ σ ∈ side K e 1 ∧ σ ≠ e 0 ∧
      chainLift K h e σ σ (liftPt (e 1)) = liftPt (e 1) ∧
      ∀ y : sideSpace K h e 0, chainLift K h e σ σ y = A y := by
  obtain ⟨K, h, e, hK, hcv, hP, hh, hT⟩ := ProjectiveFaces.Triangle.Checks.hyps_satisfiable
  obtain ⟨QX, QY, QZ, μ, hX, -, -, -, hXex, -, hmain⟩ := perspectivityAngle hK hcv hP hh hT
  obtain ⟨s, hs⟩ := ProjectiveFaces.Norm.exists_ne_zero_sideSpace hK hcv hP hh hT 1
  obtain ⟨σ, ⟨hσ, hσ0, hc⟩, -⟩ := hXex s
  obtain ⟨-, A, ⟨-, h1, -, hY, -⟩, -⟩ := hmain s s hs hs σ σ hσ hσ0 hc hσ hσ0 hc
  exact ⟨K, h, e, σ, A, hT, hσ.1, hσ0, h1, hY⟩

/-- The square on `ℝ`, a positive definite form. -/
theorem sq_eq (x : ℝ) : QuadraticMap.sq (R := ℝ) (A := ℝ) x = x * x := rfl

theorem sq_posDef : (QuadraticMap.sq (R := ℝ) (A := ℝ)).PosDef := fun x hx => by
  rw [sq_eq]
  exact mul_self_pos.2 hx

/-- `angleFormulas` on `X = Y = Z = ℝ` with `μ` the product, `s = 1`, `t = -1` and `A = -1`:
the trace of `R = A/ρ` is `-1 = d cos θ` with `d = 1`, `θ = π`. -/
example : LinearMap.trace ℝ ℝ
    ((√(QuadraticMap.sq (R := ℝ) (A := ℝ) (-1) / QuadraticMap.sq (R := ℝ) (A := ℝ) 1))⁻¹ • (-LinearMap.id)) =
      -1 := by
  have hμ : ∀ x y : ℝ, QuadraticMap.sq (R := ℝ) (A := ℝ) (LinearMap.mul ℝ ℝ x y) =
      QuadraticMap.sq (R := ℝ) (A := ℝ) x * QuadraticMap.sq (R := ℝ) (A := ℝ) y := by
    intro x y
    rw [sq_eq, sq_eq, sq_eq, LinearMap.mul_apply']
    ring
  have hA : ∀ y : ℝ, LinearMap.mul ℝ ℝ 1 ((-LinearMap.id : ℝ →ₗ[ℝ] ℝ) y) =
      LinearMap.mul ℝ ℝ (-1) y := by
    intro y
    rw [LinearMap.mul_apply', LinearMap.mul_apply', LinearMap.neg_apply, LinearMap.id_apply]
    ring
  obtain ⟨-, -, -, -, -, -, -, htr, -⟩ :=
    angleFormulas hμ sq_posDef sq_posDef one_ne_zero (neg_ne_zero.2 one_ne_zero) hA
  simp only [htr, map_neg, associated_eq_self_apply ℝ, sq_eq, Module.finrank_self]
  norm_num

end ProjectiveFaces.Angles.Checks
