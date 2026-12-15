module

public import ProjectiveFaces.Albert.Spectral

/-!
# Checks for the octonionic order-three model

Non-vacuity of the hypotheses of the main statements and checks that the cone and the
idempotents are neither empty nor everything.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Albert.Checks

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Albert
open AlbertSequential AlbertSequential.NativeAnalysis

theorem unit_mem_herm : unitMat 3 ∈ Herm 3 8 := by
  rw [← toMat_albertUnit]; exact toMat_mem _

theorem albertTrace_albertUnit : albertTrace albertUnit = 3 := by
  simp [albertTrace, albertUnit]

theorem htr_unitMat : htr (unitMat 3) = 3 := by
  rw [← toMat_albertUnit, htr_toMat, albertTrace_albertUnit]

/-- The identity matrix lies in the cone (it is its own Jordan square). -/
theorem unit_mem_posCone : unitMat 3 ∈ PosCone 3 8 := by
  rw [← toMat_albertUnit, toMat_mem_posCone_iff]
  exact isPositive_idempotent _ (jordanMul_albertUnit_right _)

/-- The cone is not all of `Herm 3 8`: minus the identity is not in it. -/
theorem neg_unit_not_mem_posCone : -unitMat 3 ∉ PosCone 3 8 := by
  intro h
  rw [← toMat_albertUnit, ← map_neg, toMat_mem_posCone_iff] at h
  have hu : IsPositive albertUnit := isPositive_idempotent _ (jordanMul_albertUnit_right _)
  have h0 := isPositive_and_negative_eq_zero _ hu h
  have := albertTrace_albertUnit
  rw [h0, albertTrace_zero] at this
  norm_num at this

/-- Non-vacuity of `octSpectral`: a frame of three Jordan-orthogonal trace-one idempotents
summing to the identity exists; in particular `Idem 3 8` is nonempty. -/
theorem frame_exists : ∃ P : Fin 3 → Mat 3, (∀ i, P i ∈ Idem 3 8) ∧
    (∀ i j, i ≠ j → jprod (P i) (P j) = 0) ∧ (∀ i j, i ≠ j → hinner (P i) (P j) = 0) ∧
    ∑ i, P i = unitMat 3 := by
  obtain ⟨_, P, h1, h2, h3, h4, _⟩ := octSpectral unit_mem_herm
  exact ⟨P, h1, h2, h3, h4⟩

/-- Non-vacuity of the third part of `octPair`: two distinct members of a frame are nonzero cone
elements with zero pairing and zero Jordan product. -/
example : ∃ A A' : Mat 3, A ∈ PosCone 3 8 ∧ A' ∈ PosCone 3 8 ∧ A ≠ 0 ∧ A' ≠ 0 ∧
    hinner A A' = 0 := by
  obtain ⟨P, h1, -, h3, -⟩ := frame_exists
  have hne : ∀ i, P i ≠ 0 := fun i h => by
    have := (h1 i).2.2; rw [h, show htr (0 : Mat 3) = 0 by simp [htr]] at this; norm_num at this
  exact ⟨P 0, P 1, idem_mem_posCone (h1 0), idem_mem_posCone (h1 1), hne 0, hne 1,
    h3 0 1 (by decide)⟩

/-- Non-vacuity of `mem_posCone_iff_coeffs`, with a coefficient of each sign. -/
example : ∃ (t : Fin 3 → ℝ) (P : Fin 3 → Mat 3), (∀ i, P i ∈ Idem 3 8) ∧
    (∀ i j, i ≠ j → jprod (P i) (P j) = 0) ∧ ∑ i, t i • P i ∉ PosCone 3 8 := by
  obtain ⟨P, h1, h2, -, -⟩ := frame_exists
  refine ⟨![-1, 1, 1], P, h1, h2, fun h => ?_⟩
  have := (mem_posCone_iff_coeffs h1 h2).mp h 0
  norm_num at this

end ProjectiveFaces.Albert.Checks
