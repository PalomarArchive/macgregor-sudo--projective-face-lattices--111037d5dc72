/-
Non-vacuity and boundary checks for the associative Hermitian-matrix results.
-/
module

public import ProjectiveFaces.Assoc.Pair

@[expose] public section

namespace ProjectiveFaces.Assoc.Checks

open Matrix Quaternion ProjectiveFaces.Assoc

/-- A Hermitian quaternionic matrix that is not real: `x x*` for `x = (1, i)`. -/
noncomputable def qx : Fin 2 → ℍ[ℝ] := ![1, ⟨0, 1, 0, 0⟩]

-- the spectral theorem applies to a genuinely quaternionic Hermitian matrix
example : ∃ (U : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (t : Fin 2 → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    vecMulVec qx (star qx) = U * diagonal (fun i => algebraMap ℝ ℍ[ℝ] (t i)) * Uᴴ :=
  assocSpectral (isHermitian_vecMulVec qx)

-- the off-diagonal entry of that matrix is not real, so it is not a complex matrix in disguise
example : (vecMulVec qx (star qx)) 1 0 ≠ algebraMap ℝ ℍ[ℝ] ((vecMulVec qx (star qx) 1 0).re) := by
  intro h
  have := congrArg QuaternionAlgebra.imI h
  simp [qx, vecMulVec_apply] at this

-- order zero: the statements hold vacuously and are not contradictory
example : ∃ (U : Matrix (Fin 0) (Fin 0) ℍ[ℝ]) (t : Fin 0 → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    (0 : Matrix (Fin 0) (Fin 0) ℍ[ℝ]) = U * diagonal (fun i => algebraMap ℝ ℍ[ℝ] (t i)) * Uᴴ :=
  assocSpectral (isHermitian_zero)

-- the hypotheses of `gramPositive` are jointly satisfiable
example : List.TFAE [∀ x : Fin 2 → ℂ, 0 ≤ re (star x ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x)),
      ∀ _i : Fin 2, 0 ≤ (1 : ℝ),
      ∃ B : Matrix (Fin 2) (Fin 2) ℂ, (1 : Matrix (Fin 2) (Fin 2) ℂ) = Bᴴ * B,
      ∃ (m : ℕ) (x : Fin m → Fin 2 → ℂ),
        (1 : Matrix (Fin 2) (Fin 2) ℂ) = ∑ k, vecMulVec (x k) (star (x k))] :=
  gramPositive (U := 1) (t := fun _ => 1) (by simp) (by simp)

-- trace-one idempotents: a unit quaternionic column gives one
example : ((vecMulVec ![(⟨0, 0, 1, 0⟩ : ℍ[ℝ])] (star ![⟨0, 0, 1, 0⟩])) *
      vecMulVec ![(⟨0, 0, 1, 0⟩ : ℍ[ℝ])] (star ![⟨0, 0, 1, 0⟩]) =
      vecMulVec ![(⟨0, 0, 1, 0⟩ : ℍ[ℝ])] (star ![⟨0, 0, 1, 0⟩])) := by
  have h := (traceOne_idempotent_iff (isHermitian_vecMulVec ![(⟨0, 0, 1, 0⟩ : ℍ[ℝ])])).mpr
    ⟨_, by ext <;> simp [dotProduct], rfl⟩
  exact h.1

-- order zero: there is no trace-one idempotent and no unit column (both sides false)
example : ¬ ∃ x : Fin 0 → ℍ[ℝ], star x ⬝ᵥ x = 1 := by
  rintro ⟨x, hx⟩
  simp [dotProduct] at hx

-- positive definiteness is not vacuous
example : 0 < tracePair (1 : Matrix (Fin 1) (Fin 1) ℍ[ℝ]) 1 :=
  tracePair_pos isHermitian_one one_ne_zero

-- dimensions at small orders, including the natural-subtraction edge `n = 0`
example : Module.finrank ℝ (hermSubmodule 0 ℍ[ℝ]) = 0 := by
  have := (finrank_hermSubmodule_real_complex_quaternion (n := 0)).2.2
  omega
example : Module.finrank ℝ (hermSubmodule 2 ℍ[ℝ]) = 6 := by
  have := (finrank_hermSubmodule_real_complex_quaternion (n := 2)).2.2
  omega
example : Module.finrank ℝ (hermSubmodule 3 ℂ) = 9 := by
  have := (finrank_hermSubmodule_real_complex_quaternion (n := 3)).2.1
  omega

-- the positive cone is self-dual and contains the identity
example : (1 : Matrix (Fin 3) (Fin 3) ℍ[ℝ]) ∈ posCone 3 ℍ[ℝ] := by
  refine ⟨isHermitian_one, fun x => ?_⟩
  rw [Matrix.one_mulVec, re_star_dotProduct_self]
  exact sqNorm_nonneg x

end ProjectiveFaces.Assoc.Checks
