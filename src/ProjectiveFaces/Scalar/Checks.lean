module

public import ProjectiveFaces.Scalar.Standard

/-!
# Checks for the coefficient algebras

Non-vacuity of the hypotheses of the main statements, and the behaviour at the excluded
values of `d`.
-/

@[expose] public section

namespace ProjectiveFaces.Scalar.Checks

open ProjectiveFacesTargets ProjectiveFaces.Scalar CompositionAlgebra

/-- The four dimension hypotheses of `subalgebra` are realized. -/
example : Module.finrank ℝ (coefSub 1) = 1 ∧ Module.finrank ℝ (coefSub 2) = 2 ∧
    Module.finrank ℝ (coefSub 4) = 4 ∧ Module.finrank ℝ (coefSub 8) = 8 :=
  ⟨(subalgebra (by norm_num)).1, (subalgebra (by norm_num)).1, (subalgebra (by norm_num)).1,
    (subalgebra (by norm_num)).1⟩

/-- Junk value `d = 0`: `coef 0` is the zero subspace, so it does not contain the unit; this is
why `subalgebra` is restricted to `d = 1, 2, 4, 8`. -/
example : cone ∉ coef 0 := fun h => by simpa [coord] using h 0 (Nat.zero_le _)

/-- Junk value `d = 9`: `coef 9` is everything (all conditions are vacuous). -/
example (x : Coef) : x ∈ coef 9 := fun i hi => absurd i.isLt (by omega)

/-- `normMul` is not vacuous: the unit has norm one. -/
example : csq cone = 1 := by simp [csq, cip_eq]

/-- The embeddings send the unit to the unit and preserve norms, on concrete elements. -/
example : embQuat.toLin 1 = cone ∧ csq (embComplex.toLin Complex.I) = 1 := by
  refine ⟨embQuat.map_one, ?_⟩
  rw [embComplex.map_nf, Complex.nf_eq]; simp

/-- `octEquiv` is onto the octonions of the dependency (`coef 8 = Coef`). -/
example : coef 8 = Set.univ := coef_eight_eq_univ

end ProjectiveFaces.Scalar.Checks
