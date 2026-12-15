module

public import ProjectiveFaces.Higher.Main
public import ProjectiveFaces.ModelFacesN

/-!
# Checks for Theorem 5.2

Non-vacuity of `higherState` on a model of `St₄(ℝ)` (projective dimension three), and the
dimension formula at the boundary values.
-/

@[expose] public section

namespace ProjectiveFaces.Higher.Checks

open ProjectiveFacesTargets

/-- Non-vacuity of `higherState`: its hypotheses hold for a model of `St₄(ℝ)` with `r = 3`. -/
example : ∃ (M : ℕ) (L : Set (U M)) (P : Type) (ℒ : Set (Set P)), IsCompact L ∧ Convex ℝ L ∧
    IsProjectiveSpace ℒ ∧ 2 ≤ 3 ∧ HasProjDim ℒ 3 ∧ Nonempty (Flat ℒ ≃o Face L) := by
  obtain ⟨M, L, -, h2, h3, -, P, ℒ, hP, hd, he⟩ :=
    ProjectiveFaces.ModelFacesN.modelFlatsAll (n := 4) (d := 1) (Or.inl ⟨by norm_num, Or.inl rfl⟩)
  exact ⟨M, L, P, ℒ, h2, h3, hP, by norm_num, hd, he⟩

/-- Applying `higherState` to the model gives an allowed `D` in order four, hence not `𝕆`. -/
example : ∃ (M : ℕ) (L : Set (U M)) (d : ℕ), Allowed 4 d ∧ d ≠ 8 ∧ AffIsoOn L (St 4 d) := by
  obtain ⟨M, L, -, h2, h3, -, P, ℒ, hP, hd, ⟨he⟩⟩ :=
    ProjectiveFaces.ModelFacesN.modelFlatsAll (n := 4) (d := 1) (Or.inl ⟨by norm_num, Or.inl rfl⟩)
  obtain ⟨d, hA, hiso, -⟩ := higherState L h2 h3 ℒ hP 3 (by norm_num) hd he
  refine ⟨M, L, d, hA, ?_, hiso⟩
  rintro rfl
  rcases hA with ⟨-, h | h | h⟩ | ⟨h, -⟩ <;> omega

/-- Junk check: the dimension formula uses only natural addition and multiplication; at `r = 2`,
`d = 8` it gives `dim K = 26`, at `r = 3`, `d = 1` it gives `dim K = 9`. -/
example : 2 * 26 = 2 * 2 + 8 * 2 * (2 + 1) ∧ 2 * 9 = 2 * 3 + 1 * 3 * (3 + 1) := by norm_num

end ProjectiveFaces.Higher.Checks
