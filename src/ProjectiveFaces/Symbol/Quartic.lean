module

public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Basic.Real.Basic

/-!
# The space of quartic forms through a second-order map

For a real vector space `V`, `quarticSpace V` is the space of real functions
`x ↦ K(x ⊗ x, x ⊗ x)` with `K` bilinear on `V ⊗ V`: the homogeneous quartic polynomial functions
on `V`. It is finite-dimensional when `V` is, so finitely many points are unisolvent for it
(`ProjectiveFaces.FiniteTests.independentTests`). The two lemmas below show that the quartic
functions occurring in the symbol computation for the second fundamental form, namely
`x ↦ P(B(x,x), B(x,x))` and `x ↦ a(x)² ℓ(B(x,x))`, belong to it.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Symbol

open TensorProduct

variable (V : Type*) [AddCommGroup V] [Module ℝ V]

/-- The quartic diagonal `K ↦ (x ↦ K (x ⊗ x) (x ⊗ x))`. -/
def quarticDiag : ((V ⊗[ℝ] V) →ₗ[ℝ] (V ⊗[ℝ] V) →ₗ[ℝ] ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun K x := K (x ⊗ₜ x) (x ⊗ₜ x)
  map_add' K K' := by ext x; simp
  map_smul' r K := by ext x; simp

/-- The homogeneous quartic polynomial functions on `V`. -/
def quarticSpace : Submodule ℝ (V → ℝ) := LinearMap.range (quarticDiag V)

instance [FiniteDimensional ℝ V] : FiniteDimensional ℝ (quarticSpace V) := by
  unfold quarticSpace; infer_instance

variable {V}
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- `x ↦ P(B(x,x), B(x,x))` is quartic. -/
theorem bilin_mem_quarticSpace (P : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (B : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    (fun x => P (B x x) (B x x)) ∈ quarticSpace V := by
  refine ⟨P.compl₁₂ (TensorProduct.lift B) (TensorProduct.lift B), ?_⟩
  ext x; simp [quarticDiag]

/-- `x ↦ a(x)² ℓ(B(x,x))` is quartic. -/
theorem sq_mul_mem_quarticSpace (a : V →ₗ[ℝ] ℝ) (ℓ : W →ₗ[ℝ] ℝ) (B : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    (fun x => a x ^ 2 * ℓ (B x x)) ∈ quarticSpace V := by
  refine ⟨(LinearMap.mul ℝ ℝ).compl₁₂
    (TensorProduct.lift ((LinearMap.mul ℝ ℝ).compl₁₂ a a)) (ℓ ∘ₗ TensorProduct.lift B), ?_⟩
  ext x; simp [quarticDiag, sq]

end ProjectiveFaces.Symbol
