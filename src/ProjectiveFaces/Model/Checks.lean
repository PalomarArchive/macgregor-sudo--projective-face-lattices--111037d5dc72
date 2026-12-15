module

public import ProjectiveFaces.Model.Main
public import ProjectiveFaces.Minors.Checks

/-!
# Checks for the assembled setup lemma

Non-vacuity: `hermitianFacts` is instantiated at the octonionic plane `(3, 8)` and the real plane
`(3, 1)`; its first clause is applied to the trace-one idempotent `E₀₀`, and the spanning clause to
the open set of all matrices.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Model.Checks

open ProjectiveFacesTargets ProjectiveFaces.Herm ProjectiveFaces.Spectral ProjectiveFaces.Minors
  ProjectiveFaces.Minors.Checks ProjectiveFaces.Model Set

example := hermitianFacts allowed38
example := hermitianFacts allowed31

example : ∃ (g : hermSub 3 8 ≃ₗ[ℝ] hermSub 3 8) (t : Fin 3 → ℝ), IsJordanAut g ∧
    (∃ D : hermSub 3 8, (D : Mat 3) = ∑ i, t i • diagUnit 3 i ∧
      (g D : Mat 3) = diagUnit 3 ⟨0, by norm_num⟩) := by
  obtain ⟨g, t, hg, -, -, -, -, hD, -⟩ :=
    (hermitianFacts allowed38).1 _ (e00_idem allowed38).1
  exact ⟨g, t, hg, hD⟩

example : Submodule.span ℝ (Idem 3 8 ∩ univ) = hermSub 3 8 :=
  (hermitianFacts allowed38).2.2.2.2.2.2.2.2.2.2.2.2.2.1 univ isOpen_univ
    ⟨_, e00_idem allowed38, mem_univ _⟩

end ProjectiveFaces.Model.Checks
