module

public import ProjectiveFaces.ModelFacesN.Main
public import ProjectiveFaces.Modular.Order3

/-!
# Checks for the face lattices of the models of every order

Non-vacuity and boundary cases: the face of the whole space is the whole model and the face of
the zero subspace is empty; at order zero there are no states; the hypotheses of Theorem A hold
for `St 4 1` with `r = 3`; and `modelHyp4` fits the hypothesis of
`ProjectiveFaces.Modular.modularIffFreeJoin_of'`.
-/

@[expose] public section

namespace ProjectiveFaces.ModelFacesN.Checks

open Matrix ProjectiveFacesTargets ProjectiveFaces.Assoc ProjectiveFaces.ModelFacesN
open scoped Quaternion

/-- The face of the whole space is the whole model. -/
example (n : ℕ) : faceOf (⊤ : Submodule ℝ (Fin n → ℝ)) = stA n ℝ := by
  ext A; simp [mem_faceOf]

/-- The face of the zero subspace is empty: a state with all rows zero has trace zero. -/
example (n : ℕ) : faceOf (⊥ : Submodule ℍ[ℝ] (Fin n → ℍ[ℝ])) = ∅ := by
  ext A
  simp only [mem_faceOf, Submodule.mem_bot, Set.mem_empty_iff_false, iff_false, not_and]
  intro hA hrow
  have h0 : A = 0 := by
    funext i j
    have := congrFun (hrow (Pi.single i 1)) j
    simpa [vecMul, dotProduct, Pi.single_apply] using this
  have := hA.2
  rw [h0, trace_zero, map_zero] at this
  exact zero_ne_one this

/-- Order zero (junk case): there are no states. -/
example : stA 0 ℂ = ∅ := by
  ext A; simp [stA, trace]

/-- Theorem A's hypotheses with `r = 3` hold for `St 4 1`. -/
example : ∃ (M : ℕ) (L : Set (U M)), L.Nonempty ∧ IsCompact L ∧ Convex ℝ L ∧
    AffIsoOn L (St 4 1) ∧ ∃ (P : Type) (ℒ : Set (Set P)), IsProjectiveSpace ℒ ∧ 2 ≤ 3 ∧
      HasProjDim ℒ 3 ∧ Nonempty (Flat ℒ ≃o Face L) := by
  obtain ⟨M, L, h1, h2, h3, h4, P, ℒ, hP, hd, he⟩ :=
    modelFlatsN (n := 4) (d := 1) (Or.inl ⟨by norm_num, Or.inl rfl⟩) (by norm_num)
  exact ⟨M, L, h1, h2, h3, h4, P, ℒ, hP, by norm_num, hd, he⟩

/-- `modelHyp4` discharges the model hypothesis of Theorem B. -/
example := @ProjectiveFaces.Modular.modularIffFreeJoin_of' (hModel4 := modelHyp4)

end ProjectiveFaces.ModelFacesN.Checks
