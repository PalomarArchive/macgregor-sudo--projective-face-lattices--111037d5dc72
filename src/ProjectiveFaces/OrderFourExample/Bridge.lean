module

public import ProjectiveFaces.OrderFourExample.Model
public import ProjectiveFaces.OrderFourExample.Compact
public import ProjectiveFaces.OrderFourExample.Transfer
public import ProjectiveFaces.Herm.Matrix

/-!
# The paper's model `S₄(D)` and density matrices

For `D = ℝ` or `ℂ` the entrywise embedding of matrices over `D` into the coefficient matrices
carries the positive semidefinite matrices of trace one (density matrices) onto `Sₙ(D)`. For an
affine copy `K ⊆ ℝ^N` of `S₄(D)` with full affine hull this gives an affine map `F` from matrices to
`ℝ^N` carrying the density matrices onto `K`, with an affine left inverse `G` on `K`, and a linear
map `Ξ` from matrices to the coefficients `ℝ × ℝ^N` of affine functions with
`Ξ(Q)(F ρ) = Re tr (Q ρ)`. On Hermitian matrices `Ξ` is a linear isomorphism, by the dimension
count `dim Herm₄(D) = N + 1`: every affine function on `ℝ^N` is `x ↦ Re tr (Q G(x))` for exactly
one Hermitian `Q`. This is the paper's parametrization of affine functionals on `S₄(D)` by
Hermitian matrices, stated for the paper's own objects.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.OrderFourExample

open ProjectiveFacesTargets ProjectiveFaces.Herm ProjectiveFaces.SupportBase Set Module Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

/-! ### Density matrices and the model -/

section Bridge

variable {𝕜 : Type*} [RCLike 𝕜] [ProjectiveFaces.Assoc.AssocScalar 𝕜] {d n : ℕ}

theorem posCone_iff (hre : ∀ z : 𝕜, ProjectiveFaces.Assoc.re z = RCLike.re z)
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    (A ∈ ProjectiveFaces.Assoc.posCone n 𝕜 ∧ ProjectiveFaces.Assoc.re (trace A) = 1) ↔
      A ∈ states 𝕜 (Fin n) := by
  constructor
  · rintro ⟨⟨hH, hq⟩, htr⟩
    have hP : A.PosSemidef := posSemidef_iff_re.2 ⟨hH, fun x => by rw [← hre]; exact hq x⟩
    refine ⟨hP, ?_⟩
    rw [trace_eq_re hP, ← hre, htr]; simp
  · rintro ⟨hP, htr⟩
    refine ⟨⟨hP.isHermitian, fun x => by rw [hre]; exact hP.re_dotProduct_nonneg x⟩, ?_⟩
    rw [hre, htr]; simp

/-- **Density matrices and the model**: the entrywise embedding carries the density matrices of
order `n` over `D` onto `Sₙ(D)`. -/
theorem matMap_states (fm : MatEmb 𝕜 d) (hd : d ≠ 8)
    (hre : ∀ z : 𝕜, ProjectiveFaces.Assoc.re z = RCLike.re z) :
    matMap fm '' states 𝕜 (Fin n) = St n d := by
  ext B; constructor
  · rintro ⟨A, hA, rfl⟩; exact (matMap_mem_St_iff fm hd A).2 ((posCone_iff hre A).2 hA)
  · intro hB
    obtain ⟨A, rfl⟩ := exists_matMap fm (fun i j => hB.1.1.1 i j)
    exact ⟨A, (posCone_iff hre A).1 ((matMap_mem_St_iff fm hd A).1 hB), rfl⟩

end Bridge

theorem re_real (z : ℝ) : ProjectiveFaces.Assoc.re z = RCLike.re z := rfl

theorem re_complex (z : ℂ) : ProjectiveFaces.Assoc.re z = RCLike.re z := rfl

/-- `S₄(ℝ)` is the image of the real density matrices of order four. -/
theorem matMap_states_real : matMap matReal '' states ℝ (Fin 4) = St 4 1 :=
  matMap_states matReal (by norm_num) re_real

/-- `S₄(ℂ)` is the image of the complex density matrices of order four. -/
theorem matMap_states_complex : matMap matComplex '' states ℂ (Fin 4) = St 4 2 :=
  matMap_states matComplex (by norm_num) re_complex

end ProjectiveFaces.OrderFourExample
