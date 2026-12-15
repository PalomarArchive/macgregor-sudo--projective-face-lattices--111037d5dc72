module

public import ProjectiveFaces.OrderFourExample.Main

/-!
# Checks for the state space of order four

Concrete members of the sets named in `rankBoundary` and `properFamily`.
-/

@[expose] public section

namespace ProjectiveFaces.OrderFourExample

open Matrix
open scoped ComplexOrder

/-- The rank-one member `4 e₀ e₀*` lies in the family, over `ℂ`. -/
example : (P₁ : Matrix (Fin 4) (Fin 4) ℂ) ∈ famE ℂ (Fin 4) := P₁_mem

/-- The midpoint of the segment is a rank-two member, over `ℝ`. -/
example : (P₁ : Matrix (Fin 4) (Fin 4) ℝ) + (1 / 2 : ℝ) • (P₂ - P₁) ∈ famE ℝ (Fin 4) :=
  seg_mem ⟨by norm_num, by norm_num⟩

/-- The pure state `e₀ e₀*` is an extreme point. -/
example : pure (bas (𝕜 := ℝ) 0) ∈ (states ℝ (Fin 4)).extremePoints ℝ :=
  pure_extreme (by simpa using bas_dot (𝕜 := ℝ) 0 0)

/-- The identity is positive definite, so `tr ρ` vanishes on no state. -/
example (ρ : Matrix (Fin 4) (Fin 4) ℂ) (hρ : ρ ∈ states ℂ (Fin 4)) : 0 < fval 1 ρ :=
  posDef_pos PosDef.one hρ

/-- `4 e₀ e₀ᵀ` is a rank-one member over `ℝ`. -/
example : (P₁ : Matrix (Fin 4) (Fin 4) ℝ) ∈ rankOneFam ℝ (Fin 4) :=
  ⟨bas 0, by simpa using bas_dot (𝕜 := ℝ) 0 0, by simp [P₁]⟩

end ProjectiveFaces.OrderFourExample
