module

public import ProjectiveFaces.Symbol.Construct
public import CompositionAlgebras.Composition.Instances

/-!
# Non-vacuity checks for the tensor system

Over the complex numbers (`dim_ℝ ℂ = 2`) the polarized map `J(·,·)` on `ℂ²` has model type, the
hypotheses of `tensorSystem` hold, and a Hessian satisfying the hypotheses of its conclusion
exists (first component `J(·,·)`, second component zero).
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Symbol.Examples

open CompositionAlgebra ProjectiveFaces.SpinBasic ProjectiveFaces.Symbol Module

/-- The polarized map `J(·, ·)` on `ℂ²` as a continuous bilinear map. -/
def modelB : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] Herm2 ℂ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : ((ℂ × ℂ) →ₗ[ℝ] Herm2 ℂ) ≃ₗ[ℝ]
      ((ℂ × ℂ) →L[ℝ] Herm2 ℂ)).toLinearMap ∘ₗ JpairBil)

theorem modelB_apply (x y : ℂ × ℂ) : modelB x y = Jpair x y := rfl

theorem modelB_isModelType : IsModelType ℂ modelB :=
  ⟨LinearEquiv.refl ℝ _, LinearEquiv.refl ℝ _, fun _ _ => rfl⟩

theorem two_le_finrank_complex : 2 ≤ finrank ℝ ℂ := by
  rw [Complex.finrank_real_complex]

/-- The splitting `E = Herm₂(ℂ) × ℝ` used in the checks. -/
def eSplit : (Herm2 ℂ × ℝ) ≃L[ℝ] Herm2 ℂ × ℝ := ContinuousLinearEquiv.refl ℝ _

/-- The tensor system exists at the model map. -/
example := tensorSystem two_le_finrank_complex eSplit modelB modelB_isModelType

/-- A Hessian with first component `J(·,·)` and second component zero. -/
def modelH : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] (Herm2 ℂ × ℝ) :=
  postLL (ContinuousLinearMap.inl ℝ (Herm2 ℂ) ℝ) modelB

theorem bPart_modelH : bPart eSplit modelH = modelB := by
  ext x y <;> rfl

/-- The hypotheses on `H` in the conclusion of `tensorSystem` are satisfiable. -/
example : IsModelType ℂ (bPart eSplit modelH) ∧
    ∃ α : Herm2 ℂ →L[ℝ] ℝ, ∀ x x', cPart eSplit modelH x x' = α (bPart eSplit modelH x x') :=
  ⟨bPart_modelH ▸ modelB_isModelType, 0, fun _ _ => rfl⟩

end ProjectiveFaces.Symbol.Examples
