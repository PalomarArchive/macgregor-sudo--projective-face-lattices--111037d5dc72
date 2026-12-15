module

public import ProjectiveFaces.Herm.Basic
public import ProjectiveFaces.Assoc.Pair

/-!
# Hermitian matrices over `ℝ`, `ℂ`, `ℍ` as ordinary matrices

For `d = 1, 2, 4` the coefficient carrier `coef d` is a copy of the associative algebra
`D = ℝ, ℂ, ℍ[ℝ]`. A `MatEmb D d` is a real-linear injection of `D` onto `coef d` carrying the
product to `cmul`, the involution `star` to `cconj` and the real part `re` (of
`ProjectiveFaces.Assoc`) to the real part of the first quaternion. Applying it entrywise,
`matMap` identifies Mathlib matrices `Matrix (Fin n) (Fin n) D` with coefficient matrices, and

* carries the matrix product to `mmul` and the Jordan product to `jprod` (`mmul_matMap`,
  `jprod_matMap`), the real trace `re (trace A)` to `htr` (`htr_matMap`) and the real part of
  `x* (A x)` to `quadForm` (`quadForm_matMap`);
* carries Hermitian matrices exactly onto `Herm n d` (`matMap_mem_herm_iff`, `hermEquiv`);
* carries the trace pairing `ProjectiveFaces.Assoc.tracePair` to `hinner` on Hermitian matrices
  (`hinner_matMap`), the positive cone `ProjectiveFaces.Assoc.posCone` onto `PosCone n d`
  (`matMap_mem_posCone_iff`, `posCone_eq_image`), and trace-one idempotents to `Idem n d`
  (`matMap_mem_idem_iff`), so that the spectral theorem and positivity results proved there for
  Mathlib matrices apply to the shared carrier.

The three embeddings are `matReal`, `matComplex`, `matQuat`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Herm

open ProjectiveFacesTargets ProjectiveFaces.Scalar Matrix
open scoped Quaternion

set_option linter.unusedSectionVars false

/-- A real-linear injection of the associative scalar algebra `D` onto `coef d` carrying the
product, involution and real part to `cmul`, `cconj` and the real part of a coefficient. -/
structure MatEmb (D : Type*) [NormedRing D] [NormedAlgebra ℝ D] [StarRing D]
    [ProjectiveFaces.Assoc.AssocScalar D] (d : ℕ) where
  /-- The underlying linear map. -/
  toLin : D →ₗ[ℝ] Coef
  injective : Function.Injective toLin
  range_eq : Set.range toLin = coef d
  map_mul : ∀ x y : D, toLin (x * y) = cmul (toLin x) (toLin y)
  map_star : ∀ x : D, toLin (star x) = cconj (toLin x)
  map_re : ∀ x : D, (toLin x).1.re = ProjectiveFaces.Assoc.re x

/-- `ℝ` onto `coef 1`. -/
def matReal : MatEmb ℝ 1 where
  toLin := embReal.toLin
  injective := embReal.injective
  range_eq := embReal.range_eq
  map_mul := embReal.map_mul
  map_star x := by rw [star_trivial, ← embReal.map_cstar, Real.cstar_eq]
  map_re _ := rfl

/-- `ℂ` onto `coef 2`. -/
def matComplex : MatEmb ℂ 2 where
  toLin := embComplex.toLin
  injective := embComplex.injective
  range_eq := embComplex.range_eq
  map_mul := embComplex.map_mul
  map_star x := by
    rw [← embComplex.map_cstar, Complex.cstar_eq]; rfl
  map_re _ := rfl

/-- `ℍ[ℝ]` onto `coef 4`. -/
def matQuat : MatEmb ℍ[ℝ] 4 where
  toLin := embQuat.toLin
  injective := embQuat.injective
  range_eq := embQuat.range_eq
  map_mul := embQuat.map_mul
  map_star x := by rw [← quat_cstar, embQuat.map_cstar]
  map_re _ := rfl

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [StarRing D]
  [ProjectiveFaces.Assoc.AssocScalar D] {d n : ℕ} (f : MatEmb D d)

namespace MatEmb

theorem mem (x : D) : f.toLin x ∈ coef d := f.range_eq ▸ Set.mem_range_self x

theorem exists_eq {x : Coef} (hx : x ∈ coef d) : ∃ y : D, f.toLin y = x := by
  rw [← f.range_eq] at hx; exact hx

end MatEmb

/-- Entrywise application of `f`. -/
def matMap : Matrix (Fin n) (Fin n) D →ₗ[ℝ] Mat n where
  toFun A := fun i j => f.toLin (A i j)
  map_add' A B := by funext i j; exact map_add f.toLin _ _
  map_smul' r A := by funext i j; exact map_smul f.toLin r _

@[simp] theorem matMap_apply (A : Matrix (Fin n) (Fin n) D) (i j : Fin n) :
    matMap f A i j = f.toLin (A i j) := rfl

theorem matMap_injective : Function.Injective (matMap (n := n) f) := by
  intro A B h
  funext i j
  exact f.injective (congrFun (congrFun h i) j)

/-- The matrix product goes to `mmul`. -/
theorem mmul_matMap (A B : Matrix (Fin n) (Fin n) D) :
    mmul (matMap f A) (matMap f B) = matMap f (A * B) := by
  funext i j
  simp [mmul, Matrix.mul_apply, map_sum, f.map_mul]

/-- The Jordan product goes to `jprod`. -/
theorem jprod_matMap (A B : Matrix (Fin n) (Fin n) D) :
    jprod (matMap f A) (matMap f B) = matMap f ((1 / 2 : ℝ) • (A * B + B * A)) := by
  rw [jprod, mmul_matMap, mmul_matMap, map_smul, map_add]

/-- The real trace goes to `htr`. -/
theorem htr_matMap (A : Matrix (Fin n) (Fin n) D) :
    htr (matMap f A) = ProjectiveFaces.Assoc.re (trace A) := by
  simp [htr, Matrix.trace, map_sum, f.map_re]

/-- The real part of `x* (A x)` goes to `quadForm`. -/
theorem quadForm_matMap (A : Matrix (Fin n) (Fin n) D) (ξ : Fin n → D) :
    quadForm (matMap f A) (fun i => f.toLin (ξ i)) =
      ProjectiveFaces.Assoc.re (star ξ ⬝ᵥ (A *ᵥ ξ)) := by
  rw [quadForm, ← f.map_re]
  congr 2
  simp [dotProduct, mulVec, Finset.mul_sum, map_sum, f.map_mul, f.map_star]

/-- `matMap f A` is Hermitian in the coefficient sense iff `A` is a Hermitian matrix. -/
theorem matMap_mem_herm_iff (A : Matrix (Fin n) (Fin n) D) :
    matMap f A ∈ Herm n d ↔ A.IsHermitian := by
  constructor
  · rintro ⟨-, h⟩
    ext i j
    have := h j i
    simp only [matMap_apply, ← f.map_star] at this
    simpa [Matrix.conjTranspose_apply] using (f.injective this).symm
  · intro hA
    refine ⟨fun i j => f.mem _, fun i j => ?_⟩
    simp only [matMap_apply, ← f.map_star]
    rw [← hA.apply j i]

theorem exists_matMap {B : Mat n} (hB : ∀ i j, B i j ∈ coef d) :
    ∃ A : Matrix (Fin n) (Fin n) D, matMap f A = B := by
  choose A hA using fun i j => f.exists_eq (hB i j)
  exact ⟨fun i j => A i j, funext fun i => funext fun j => hA i j⟩

/-- The real-linear equivalence of Hermitian matrices over `D` with `Herm n d`. -/
def hermEquiv : ProjectiveFaces.Assoc.hermSubmodule n D ≃ₗ[ℝ] hermSub n d :=
  LinearEquiv.ofBijective
    ((matMap f).restrict fun A hA => (matMap_mem_herm_iff f A).2 hA)
    ⟨fun A B h => Subtype.ext (matMap_injective f (congrArg Subtype.val h)), fun ⟨B, hB⟩ => by
      obtain ⟨A, rfl⟩ := exists_matMap f hB.1
      exact ⟨⟨A, (matMap_mem_herm_iff f A).1 hB⟩, rfl⟩⟩

@[simp] theorem hermEquiv_apply (A : ProjectiveFaces.Assoc.hermSubmodule n D) :
    (hermEquiv f A : Mat n) = matMap f A := rfl

/-- On Hermitian matrices the pairing `hinner` is the trace pairing `Re tr (A B)`. -/
theorem hinner_matMap {A B : Matrix (Fin n) (Fin n) D} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    hinner (matMap f A) (matMap f B) = ProjectiveFaces.Assoc.tracePair A B := by
  rw [tracePair ((matMap_mem_herm_iff f A).2 hA) ((matMap_mem_herm_iff f B).2 hB),
    jprod_matMap, htr_matMap, ProjectiveFaces.Assoc.tracePair_apply]
  rw [trace_smul, trace_add, map_smul, map_add, smul_eq_mul,
    ProjectiveFaces.Assoc.re_trace_mul_comm B A]
  ring

/-- Positivity: for `d ≠ 8`, `matMap f A ∈ PosCone n d` iff `A` is in the positive cone of
Hermitian matrices over `D` (Hermitian with `Re (x* A x) ≥ 0` for all columns `x`). -/
theorem matMap_mem_posCone_iff (hd : d ≠ 8) (A : Matrix (Fin n) (Fin n) D) :
    matMap f A ∈ PosCone n d ↔ A ∈ ProjectiveFaces.Assoc.posCone n D := by
  simp only [PosCone, hd, ite_false, Set.mem_ofPred_eq, ProjectiveFaces.Assoc.posCone,
    matMap_mem_herm_iff]
  refine and_congr_right fun _ => ⟨fun h x => ?_, fun h ξ hξ => ?_⟩
  · rw [← quadForm_matMap]; exact h _ fun i => f.mem _
  · choose x hx using fun i => f.exists_eq (hξ i)
    have : ξ = fun i => f.toLin (x i) := funext fun i => (hx i).symm
    rw [this, quadForm_matMap]; exact h x

/-- `PosCone n d` is the image of the positive cone over `D` (for `d ≠ 8`). -/
theorem posCone_eq_image (hd : d ≠ 8) :
    PosCone n d = matMap f '' ProjectiveFaces.Assoc.posCone n D := by
  ext B
  constructor
  · intro hB
    obtain ⟨A, rfl⟩ := exists_matMap f hB.1.1
    exact ⟨A, (matMap_mem_posCone_iff f hd A).1 hB, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    exact (matMap_mem_posCone_iff f hd A).2 hA

/-- Trace-one idempotents correspond. -/
theorem matMap_mem_idem_iff (P : Matrix (Fin n) (Fin n) D) :
    matMap f P ∈ Idem n d ↔
      P.IsHermitian ∧ P * P = P ∧ ProjectiveFaces.Assoc.re (trace P) = 1 := by
  simp only [Idem, Set.mem_ofPred_eq, matMap_mem_herm_iff, htr_matMap]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  rw [jprod, mmul_matMap, ← two_smul ℝ (matMap f (P * P)), smul_smul]
  norm_num
  exact (matMap_injective f).eq_iff

/-- States correspond (for `d ≠ 8`). -/
theorem matMap_mem_St_iff (hd : d ≠ 8) (A : Matrix (Fin n) (Fin n) D) :
    matMap f A ∈ St n d ↔
      A ∈ ProjectiveFaces.Assoc.posCone n D ∧ ProjectiveFaces.Assoc.re (trace A) = 1 := by
  simp only [St, Set.mem_ofPred_eq, matMap_mem_posCone_iff f hd, htr_matMap]

end ProjectiveFaces.Herm
