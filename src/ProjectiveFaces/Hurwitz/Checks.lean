module

public import ProjectiveFaces.Hurwitz.Composition
public import ProjectiveFaces.Hurwitz.ForceAssoc
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic

/-!
# Non-vacuity and boundary checks for the composition and associativity statements

The hypotheses of each main statement are satisfied by a concrete example, and the
positive-dimension hypothesis of the dimension theorem cannot be dropped.
-/

@[expose] public section

namespace ProjectiveFaces.Hurwitz

open CompositionAlgebra Module
open scoped Quaternion

/-- Complex multiplication as a real bilinear map. -/
noncomputable def complexMul : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℂ := LinearMap.mul ℝ ℂ

theorem complexMul_norm (x y : ℂ) : ‖complexMul x y‖ = ‖x‖ * ‖y‖ := by
  simp [complexMul]

/-- The hypotheses of `compositionClassification` hold for complex multiplication on `ℂ`
with the unit pair `(1, 1)`, and the conclusion is available. -/
example :=
  compositionClassification rfl rfl complexMul complexMul_norm 1 1 (by simp) (by simp)

/-- `compositionClassification` with a unit pair other than the unit of the product:
the unit vectors `i` and `-i`. -/
example :=
  compositionClassification rfl rfl complexMul complexMul_norm Complex.I (-Complex.I)
    (by simp) (by simp)

/-- The hypotheses of `unitalClassification` hold for `ℂ` with its product and unit. -/
example := unitalClassification (Z := ℂ) complexMul 1 (by simp [complexMul])
  (by simp [complexMul]) complexMul_norm

/-- `compositionDim` applies to `ℂ`. -/
example : finrank ℝ ℂ = 1 ∨ finrank ℝ ℂ = 2 ∨ finrank ℝ ℂ = 4 ∨ finrank ℝ ℂ = 8 :=
  compositionDim rfl rfl (by simp) complexMul complexMul_norm

/-- Boundary check: in dimension zero the zero map satisfies the norm identity, and the
dimension `0` is not among `1, 2, 4, 8`; so the hypothesis `0 < finrank` is needed. -/
example :
    (∀ x y : EuclideanSpace ℝ (Fin 0),
      ‖(0 : EuclideanSpace ℝ (Fin 0) →ₗ[ℝ] EuclideanSpace ℝ (Fin 0) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 0)) x y‖ = ‖x‖ * ‖y‖) ∧
    ¬ (finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 1 ∨ finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 2 ∨
      finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 4 ∨ finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 8) := by
  refine ⟨fun x y => ?_, by simp⟩
  simp [Subsingleton.elim x 0]

/-- The hypothesis of `forceAssoc` holds in the quaternions (it holds in every associative
composition algebra), so the statement is not vacuous. -/
example : ∀ a b c : ℍ[ℝ], nf a • (b * c) = (b * cstar a) * (a * c) :=
  conjIdentity_of_assoc mul_assoc

/-- The imaginary hypothesis of `assoc_imag_of_conjIdentity` is met by a nonzero quaternion. -/
example : cstar (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) = -⟨0, 1, 0, 0⟩ := by
  ext <;> simp [Quaternion.cstar_eq]

end ProjectiveFaces.Hurwitz
