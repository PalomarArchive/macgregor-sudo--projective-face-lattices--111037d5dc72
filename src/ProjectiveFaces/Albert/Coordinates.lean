module

public import ProjectiveFaces.Herm.Basic
public import NativeDiagonalProduct
public import NativeMatrixTrace

/-!
# Octonionic Hermitian matrices of order three and the coordinate Albert algebra

The Hermitian matrices `Herm 3 8` of order three with octonionic entries (pairs of real
quaternions with the Cayley–Dickson product `cmul`) form the exceptional Jordan algebra. The
dependency `albert-sequential-measurements` (v3.0.1, commit `4bdf217`, module `Defs`) defines the
same algebra in coordinates: `AlbertSequential.Albert` is three real diagonal entries and the
upper entries in positions `(0,1)`, `(0,2)`, `(1,2)`, with Jordan product `jordanMul`, trace
`albertTrace` and trace form `tracePairing`. Its octonions are literally pairs of real quaternions
with the same product formula as `cmul` and the same conjugation as `cconj`.

* `toMat` and `toAlb`: the real-linear maps between the two carriers;
* `hermAlbertEquiv : hermSub 3 8 ≃ₗ[ℝ] AlbertSequential.Albert`, carrying `jprod` to `jordanMul`
  (`hermAlbertEquiv_jprod`), `htr` to `albertTrace` (`htr_eq_albertTrace`) and `hinner` to
  `tracePairing` (`hinner_eq_tracePairing`);
* `mem_posCone_iff`: on `Herm 3 8` membership in `PosCone 3 8` (the closed convex cone generated
  by Jordan squares) is square positivity `IsPositive` in `AlbertSequential.Albert`, that is, being
  a single Jordan square.

Dependency declarations used (package `albert-sequential-measurements`, commit `4bdf217`):
`AlbertSequential.albertMatrix`, `jordanMul`, `albertTrace`, `tracePairing`, `IsPositive`
(`Defs.lean`); `NativeAnalysis.albertMatrix_jordanMul`, `albertMatrix_conjugate`,
`albertMatrix_reconstruct`, `matrixRealTrace_albertMatrix` (`NativeMatrixTrace.lean`);
`NativeAnalysis.isPositive_iff_dual_squares`, `tracePairing_positive_nonnegative`
(`NativeSquareCone.lean`). The linearity proofs of `albertMatrix` follow
`albertMatrix_add`/`albertMatrix_smul` of `HorizonFive/Passive.lean` in the same package.

Reference: H. Freudenthal, *Oktaven, Ausnahmegruppen und Oktavengeometrie*, Geom. Dedicata 19
(1985) (the algebra of octonionic Hermitian matrices of order three); J. Faraut and A. Korányi,
*Analysis on symmetric cones*, Oxford 1994, Chapter V.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Albert

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm
open AlbertSequential AlbertSequential.NativeAnalysis

/-- The carrier `AlbertSequential.Albert`, written out to avoid a clash with this namespace. -/
abbrev Alb := AlbertSequential.Albert

/-! ### The two maps -/

/-- `albertMatrix` is additive. Same proof as `AlbertSequential.HorizonFive.albertMatrix_add` in the
author's package albert-sequential-measurements,
https://github.com/macgregor-sudo/albert-sequential-measurements,
commit 4bdf2176b66678627869e7e2af8654bfb4d18685, file `src/HorizonFive/Passive.lean`.
Robert R. MacGregor, Apache-2.0. Here the theorem is renamed and `Alb` abbreviates `AlbertSequential.Albert`. -/
theorem albertMatrix_add' (x y : Alb) :
    albertMatrix (x + y) = albertMatrix x + albertMatrix y := by
  funext i k
  fin_cases i <;> fin_cases k <;>
    first
    | exact octonionScalar_add (x.1 0) (y.1 0)
    | exact octonionScalar_add (x.1 1) (y.1 1)
    | exact octonionScalar_add (x.1 2) (y.1 2)
    | rfl
    | exact octonionConj_add (x.2 0) (y.2 0)
    | exact octonionConj_add (x.2 1) (y.2 1)
    | exact octonionConj_add (x.2 2) (y.2 2)

/-- `albertMatrix` is homogeneous. Same proof as `AlbertSequential.HorizonFive.albertMatrix_smul` in
the author's package albert-sequential-measurements,
https://github.com/macgregor-sudo/albert-sequential-measurements,
commit 4bdf2176b66678627869e7e2af8654bfb4d18685, file `src/HorizonFive/Passive.lean`.
Robert R. MacGregor, Apache-2.0. Here the theorem is renamed and `Alb` abbreviates `AlbertSequential.Albert`. -/
theorem albertMatrix_smul' (r : ℝ) (x : Alb) : albertMatrix (r • x) = r • albertMatrix x := by
  funext i k
  fin_cases i <;> fin_cases k <;>
    first
    | exact octonionScalar_smul r (x.1 0)
    | exact octonionScalar_smul r (x.1 1)
    | exact octonionScalar_smul r (x.1 2)
    | rfl
    | exact octonionConj_smul r (x.2 0)
    | exact octonionConj_smul r (x.2 1)
    | exact octonionConj_smul r (x.2 2)

/-- The octonionic Hermitian matrix with the given coordinates in `AlbertSequential.Albert`. -/
def toMat : Alb →ₗ[ℝ] Mat 3 where
  toFun x := fun i j => (albertMatrix x i j : Coef)
  map_add' x y := albertMatrix_add' x y
  map_smul' r x := albertMatrix_smul' r x

/-- The coordinates in `AlbertSequential.Albert` of a matrix: the real parts of the diagonal entries
and the entries in positions `(0,1)`, `(0,2)`, `(1,2)`. -/
def toAlb : Mat 3 →ₗ[ℝ] Alb where
  toFun A := ((fun i => (A i i).1.re), ![(A 0 1 : AlbertSequential.Octonion), A 0 2, A 1 2])
  map_add' A B := by
    apply Prod.ext
    · funext i; rfl
    · funext k; fin_cases k <;> rfl
  map_smul' r A := by
    apply Prod.ext
    · funext i; rfl
    · funext k; fin_cases k <;> rfl

theorem toMat_mem (x : Alb) : toMat x ∈ Herm 3 8 :=
  ⟨fun _ _ => mem_coef_eight _, fun i j => (albertMatrix_conjugate x i j).symm⟩

theorem toAlb_toMat (x : Alb) : toAlb (toMat x) = x := by
  apply Prod.ext
  · funext i; fin_cases i <;> rfl
  · funext k; fin_cases k <;> rfl

theorem toMat_toAlb {A : Mat 3} (hA : A ∈ Herm 3 8) : toMat (toAlb A) = A := by
  have h := albertMatrix_reconstruct (A : NativeOctonionMatrix)
    (fun i j => (hA.2 i j).symm)
  funext i j
  have := congrFun (congrFun h i) j
  exact this

/-- `toMat` carries the Jordan product `jordanMul` to `jprod`. -/
theorem toMat_jordanMul (x y : Alb) : toMat (jordanMul x y) = jprod (toMat x) (toMat y) := by
  have h := albertMatrix_jordanMul x y
  funext i j
  exact congrFun (congrFun h i) j

/-- `toMat` carries the trace `albertTrace` to `htr`. -/
theorem htr_toMat (x : Alb) : htr (toMat x) = albertTrace x :=
  matrixRealTrace_albertMatrix x

/-- `toMat` carries the trace form `tracePairing` to `hinner`. -/
theorem hinner_toMat (x y : Alb) : hinner (toMat x) (toMat y) = tracePairing x y := by
  rw [tracePair (toMat_mem x) (toMat_mem y), ← toMat_jordanMul, htr_toMat]
  rfl

/-! ### The equivalence -/

/-- The real-linear equivalence between `Herm 3 8` and `AlbertSequential.Albert`. -/
def hermAlbertEquiv : hermSub 3 8 ≃ₗ[ℝ] Alb where
  toFun A := toAlb (A : Mat 3)
  invFun x := ⟨toMat x, toMat_mem x⟩
  map_add' A B := map_add toAlb (A : Mat 3) B
  map_smul' r A := map_smul toAlb r (A : Mat 3)
  left_inv A := Subtype.ext (toMat_toAlb A.2)
  right_inv x := toAlb_toMat x

@[simp] theorem hermAlbertEquiv_apply (A : hermSub 3 8) :
    hermAlbertEquiv A = toAlb (A : Mat 3) := rfl

@[simp] theorem hermAlbertEquiv_symm_apply (x : Alb) :
    (hermAlbertEquiv.symm x : Mat 3) = toMat x := rfl

/-- `hermAlbertEquiv` carries `jprod` to `jordanMul`. -/
theorem hermAlbertEquiv_jprod (A B : hermSub 3 8) :
    hermAlbertEquiv ⟨jprod (A : Mat 3) B, jprod_mem (by norm_num) A.2 B.2⟩ =
      jordanMul (hermAlbertEquiv A) (hermAlbertEquiv B) := by
  apply hermAlbertEquiv.symm.injective
  apply Subtype.ext
  rw [LinearEquiv.symm_apply_apply, hermAlbertEquiv_symm_apply, toMat_jordanMul]
  simp only [hermAlbertEquiv_apply, toMat_toAlb A.2, toMat_toAlb B.2]

/-- `hermAlbertEquiv` carries `htr` to `albertTrace`. -/
theorem htr_eq_albertTrace (A : hermSub 3 8) :
    htr (A : Mat 3) = albertTrace (hermAlbertEquiv A) := by
  rw [← htr_toMat, hermAlbertEquiv_apply, toMat_toAlb A.2]

/-- `hermAlbertEquiv` carries `hinner` to `tracePairing`. -/
theorem hinner_eq_tracePairing (A B : hermSub 3 8) :
    hinner (A : Mat 3) B = tracePairing (hermAlbertEquiv A) (hermAlbertEquiv B) := by
  rw [← hinner_toMat, hermAlbertEquiv_apply, hermAlbertEquiv_apply, toMat_toAlb A.2,
    toMat_toAlb B.2]

/-! ### The positive cone -/

theorem isClosed_herm : IsClosed (Herm 3 8) :=
  (hermSub 3 8).isClosed_of_finiteDimensional

/-- The Hermitian matrices pairing nonnegatively with every Jordan square; it equals the positive
cone (`posCone_eq_dualSet`). -/
def dualSet : Set (Mat 3) :=
  {A | A ∈ Herm 3 8 ∧ ∀ Y ∈ Herm 3 8, 0 ≤ hinner A (jprod Y Y)}

theorem isClosed_dualSet : IsClosed dualSet := by
  change IsClosed (Herm 3 8 ∩ {A | ∀ Y ∈ Herm 3 8, 0 ≤ hinner A (jprod Y Y)})
  apply isClosed_herm.inter
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun Y => isClosed_iInter fun _ => ?_
  have hc : Continuous fun A : Mat 3 => hinnerBil 3 A (jprod Y Y) :=
    ((hinnerBil 3).flip (jprod Y Y)).continuous_of_finiteDimensional
  exact isClosed_le continuous_const hc

theorem mem_squareHull_iff {A : Mat 3} :
    A ∈ squareHull 3 8 ↔ A ∈ Herm 3 8 ∧ IsPositive (toAlb A) := by
  constructor
  · intro hA
    have hD : A ∈ dualSet := by
      apply hA dualSet isClosed_dualSet
      · refine ⟨(hermSub 3 8).zero_mem, fun Y _ => ?_⟩
        simp [← hinnerBil_apply]
      · intro X hX
        refine ⟨jprod_mem (by norm_num) hX hX, fun Y hY => ?_⟩
        rw [← toMat_toAlb hX, ← toMat_toAlb hY, ← toMat_jordanMul, ← toMat_jordanMul,
          hinner_toMat]
        exact tracePairing_positive_nonnegative _ _ (isPositive_square _) (isPositive_square _)
      · rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
        refine ⟨(hermSub 3 8).add_mem ha hb, fun Y hY => ?_⟩
        have := add_nonneg (ha' Y hY) (hb' Y hY)
        simpa [← hinnerBil_apply] using this
      · rintro t ht a ⟨ha, ha'⟩
        refine ⟨(hermSub 3 8).smul_mem t ha, fun Y hY => ?_⟩
        have := mul_nonneg ht (ha' Y hY)
        simpa [← hinnerBil_apply] using this
    refine ⟨hD.1, (isPositive_iff_dual_squares _).mpr fun y => ?_⟩
    have := hD.2 (toMat y) (toMat_mem y)
    rw [← toMat_jordanMul] at this
    rw [← hinner_toMat, toMat_toAlb hD.1]
    exact this
  · rintro ⟨hA, y, hy⟩ C _ _ hsq _ _
    have : A = jprod (toMat y) (toMat y) := by
      rw [← toMat_jordanMul, ← hy, toMat_toAlb hA]
    rw [this]
    exact hsq _ (toMat_mem y)

/-- On `Herm 3 8`, membership in the positive cone is square positivity in
`AlbertSequential.Albert`. -/
theorem mem_posCone_iff {A : Mat 3} :
    A ∈ PosCone 3 8 ↔ A ∈ Herm 3 8 ∧ IsPositive (toAlb A) := by
  simp only [PosCone, Set.mem_ofPred_eq, mem_squareHull_iff, ↓reduceIte]
  tauto

theorem mem_dualSet_iff {A : Mat 3} :
    A ∈ dualSet ↔ A ∈ Herm 3 8 ∧ IsPositive (toAlb A) := by
  constructor
  · intro hD
    refine ⟨hD.1, (isPositive_iff_dual_squares _).mpr fun y => ?_⟩
    have := hD.2 (toMat y) (toMat_mem y)
    rw [← toMat_jordanMul] at this
    rw [← hinner_toMat, toMat_toAlb hD.1]
    exact this
  · rintro ⟨hA, hpos⟩
    refine ⟨hA, fun Y hY => ?_⟩
    rw [← toMat_toAlb hA, ← toMat_toAlb hY, ← toMat_jordanMul, hinner_toMat]
    exact tracePairing_positive_nonnegative _ _ hpos (isPositive_square _)

/-- The positive cone is the set of Hermitian matrices pairing nonnegatively with every Jordan
square. -/
theorem posCone_eq_dualSet : PosCone 3 8 = dualSet := by
  ext A
  rw [mem_posCone_iff, mem_dualSet_iff]

theorem toMat_mem_posCone_iff (x : Alb) : toMat x ∈ PosCone 3 8 ↔ IsPositive x := by
  rw [mem_posCone_iff, toAlb_toMat]
  exact and_iff_right (toMat_mem x)

end ProjectiveFaces.Albert
