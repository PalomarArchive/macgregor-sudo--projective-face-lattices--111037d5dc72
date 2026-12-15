module

public import ProjectiveFaces.Spectral.Auto
public import ProjectiveFaces.Spectral.Octonion
public import AcceptedRootAtomAdapter

/-!
# Transitivity on frames in the octonionic model

Any Jordan frame of `Herm 3 8` is carried to the diagonal frame by an automorphism of the Albert
algebra. This is `AlbertSequential.native_frame_to_standardFrame` of the package
albert-sequential-measurements (the author's published package, version 3.0.1, commit `4bdf217`,
file `src/AcceptedRootAtomAdapter.lean`), used here through the identification
`ProjectiveFaces.Albert.toAlb`/`toMat` of `Herm 3 8` with `AlbertSequential.Albert`. Composing
one such automorphism with the inverse of another relates any two frames.

Reference: I. Yokota, *Exceptional Lie groups*, Proposition 2.8.2 (diagonalization in the
Albert algebra by the compact group F₄); J. Faraut and A. Korányi, *Analysis on symmetric cones*,
Theorem IV.2.5.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Spectral

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Albert
open AlbertSequential

set_option linter.unusedSectionVars false

theorem toMat_injective' : Function.Injective toMat :=
  fun x y h => by rw [← toAlb_toMat x, h, toAlb_toMat]

/-- A frame of `Herm 3 8`, read in `AlbertSequential.Albert`. -/
def albertFrameOf {P : Fin 3 → Mat 3} (hP : IsFrame 3 8 P) : NativeJordanFrame where
  atom i := toAlb (P i)
  atoms i := by
    refine ⟨toMat_injective' ?_, ?_⟩
    · rw [toMat_jordanMul, toMat_toAlb (hP.1 i).1]; exact (hP.1 i).2.1
    · rw [← htr_toMat, toMat_toAlb (hP.1 i).1]; exact (hP.1 i).2.2
  orthogonal i j hij := toMat_injective' (by
    rw [toMat_jordanMul, toMat_toAlb (hP.1 i).1, toMat_toAlb (hP.1 j).1, hP.2.1 i j hij,
      map_zero])
  sum_unit := toMat_injective' (by
    rw [map_sum, toMat_albertUnit]
    simp_rw [toMat_toAlb (hP.1 _).1]
    exact hP.2.2)

theorem albertAut_symm_mul (g : NativeAlbertAutomorphism) (x y : Alb) :
    g.linearEquiv.symm (jordanMul x y) =
      jordanMul (g.linearEquiv.symm x) (g.linearEquiv.symm y) := by
  apply g.linearEquiv.injective
  rw [g.preserves_product]; simp

/-- **Transitivity on frames**, octonionic model: two Jordan frames of `Herm 3 8` are related
by a Jordan automorphism. -/
theorem oct_frame_trans {P Q : Fin 3 → Mat 3} (hP : IsFrame 3 8 P) (hQ : IsFrame 3 8 Q) :
    ∃ g : hermSub 3 8 ≃ₗ[ℝ] hermSub 3 8, IsJordanAut g ∧
      ∀ i (A : hermSub 3 8), (A : Mat 3) = P i → (g A : Mat 3) = Q i := by
  obtain ⟨gP, hgP⟩ := native_frame_to_standardFrame (albertFrameOf hP)
  obtain ⟨gQ, hgQ⟩ := native_frame_to_standardFrame (albertFrameOf hQ)
  let e : Alb ≃ₗ[ℝ] Alb := gP.linearEquiv.trans gQ.linearEquiv.symm
  have he_mul : ∀ x y, e (jordanMul x y) = jordanMul (e x) (e y) := fun x y => by
    simp only [e, LinearEquiv.trans_apply, gP.preserves_product, albertAut_symm_mul]
  have he_tr : ∀ x, albertTrace (e x) = albertTrace x := fun x => by
    simp only [e, LinearEquiv.trans_apply]
    rw [← gQ.preserves_trace, LinearEquiv.apply_symm_apply, gP.preserves_trace]
  refine ⟨hermAlbertEquiv.trans (e.trans hermAlbertEquiv.symm), ⟨fun A B C hC => ?_, fun A => ?_⟩,
    fun i A hA => ?_⟩
  · simp only [LinearEquiv.trans_apply, hermAlbertEquiv_apply, hermAlbertEquiv_symm_apply]
    rw [hC, jprod_eq A.2 B.2, toAlb_toMat, he_mul, toMat_jordanMul]
  · simp only [LinearEquiv.trans_apply, hermAlbertEquiv_apply, hermAlbertEquiv_symm_apply]
    rw [htr_toMat, he_tr, ← htr_toMat, toMat_toAlb A.2]
  · simp only [LinearEquiv.trans_apply, hermAlbertEquiv_apply, hermAlbertEquiv_symm_apply, e]
    have h1 : gP.linearEquiv (toAlb (A : Mat 3)) = diagAtom i := by rw [hA]; exact hgP i
    have h2 : gQ.linearEquiv.symm (diagAtom i) = toAlb (Q i) := by
      rw [← hgQ i]; simp [albertFrameOf]
    rw [h1, h2, toMat_toAlb (hQ.1 i).1]

end ProjectiveFaces.Spectral
