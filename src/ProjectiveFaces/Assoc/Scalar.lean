/-
Real, complex and quaternionic scalars with their real part.

A small class collecting the properties of `ℝ`, `ℂ` and the real quaternions `ℍ[ℝ]` that the
matrix arguments of this module use: a finite-dimensional real normed algebra with involution
in which `star x * x = ‖x‖²`, and a real-part functional `re` that is symmetric under the
involution and cyclic.  The real part is determined by the other data: `x + star x` is
self-adjoint, hence equal to `algebraMap (re (x + star x))`, and `re (x + star x) = 2 re x`.
-/
module

public import Mathlib.Analysis.Quaternion
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

namespace ProjectiveFaces.Assoc

open Quaternion

/-- The real, complex and quaternionic scalars: a real normed algebra with involution, a real
part `re` with `re (star x) = re x` and `re (x * y) = re (y * x)`, `star x * x = ‖x‖²`, and
self-adjoint elements real.  Instances: `ℝ`, `ℂ`, `ℍ[ℝ]`. -/
class AssocScalar (D : Type*) [NormedRing D] [NormedAlgebra ℝ D] [StarRing D] where
  /-- The real part. -/
  re : D →ₗ[ℝ] ℝ
  re_star : ∀ x : D, re (star x) = re x
  re_mul_comm : ∀ x y : D, re (x * y) = re (y * x)
  star_mul_self : ∀ x : D, star x * x = algebraMap ℝ D (‖x‖ ^ 2)
  star_algebraMap : ∀ r : ℝ, star (algebraMap ℝ D r) = algebraMap ℝ D r
  re_algebraMap : ∀ r : ℝ, re (algebraMap ℝ D r) = r
  eq_algebraMap_re_of_star_eq : ∀ x : D, star x = x → x = algebraMap ℝ D (re x)

noncomputable instance instAssocScalarReal : AssocScalar ℝ where
  re := LinearMap.id
  re_star _ := rfl
  re_mul_comm x y := mul_comm x y
  star_mul_self x := by simp [Real.norm_eq_abs, pow_two]
  star_algebraMap _ := rfl
  re_algebraMap _ := rfl
  eq_algebraMap_re_of_star_eq _ _ := rfl

noncomputable instance instAssocScalarComplex : AssocScalar ℂ where
  re := Complex.reLm
  re_star x := by simp
  re_mul_comm x y := by rw [mul_comm]
  star_mul_self x := by
    rw [Complex.coe_algebraMap]
    simpa using Complex.conj_mul' x
  star_algebraMap r := by simp [Complex.coe_algebraMap]
  re_algebraMap r := by simp [Complex.coe_algebraMap]
  eq_algebraMap_re_of_star_eq x hx := by
    rw [Complex.coe_algebraMap]
    exact (Complex.conj_eq_iff_re.mp hx).symm

/-- The real part of a real quaternion, as a real-linear map. -/
noncomputable def quaternionRe : ℍ[ℝ] →ₗ[ℝ] ℝ where
  toFun x := x.re
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable instance instAssocScalarQuaternion : AssocScalar ℍ[ℝ] where
  re := quaternionRe
  re_star x := by simp [quaternionRe]
  re_mul_comm x y := by simp only [quaternionRe, LinearMap.coe_mk, AddHom.coe_mk, Quaternion.re_mul]; ring
  star_mul_self x := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, Quaternion.algebraMap_def, pow_two]
  star_algebraMap r := by simp
  re_algebraMap r := by simp [quaternionRe]
  eq_algebraMap_re_of_star_eq x hx := by
    rw [Quaternion.algebraMap_def]
    exact Quaternion.star_eq_self.mp hx

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [StarRing D] [AssocScalar D]

/-- Shorthand for the real part. -/
noncomputable abbrev re : D →ₗ[ℝ] ℝ := AssocScalar.re

theorem re_star (x : D) : re (star x) = re x := AssocScalar.re_star x

theorem re_mul_comm (x y : D) : re (x * y) = re (y * x) := AssocScalar.re_mul_comm x y

theorem star_mul_self' (x : D) : star x * x = algebraMap ℝ D (‖x‖ ^ 2) :=
  AssocScalar.star_mul_self x

theorem star_algebraMap' (r : ℝ) : star (algebraMap ℝ D r) = algebraMap ℝ D r :=
  AssocScalar.star_algebraMap r

theorem re_algebraMap (r : ℝ) : re (algebraMap ℝ D r) = r := AssocScalar.re_algebraMap r

theorem eq_algebraMap_re_of_star_eq {x : D} (hx : star x = x) : x = algebraMap ℝ D (re x) :=
  AssocScalar.eq_algebraMap_re_of_star_eq x hx

theorem re_star_mul_self (x : D) : re (star x * x) = ‖x‖ ^ 2 := by
  rw [star_mul_self', re_algebraMap]

theorem mul_star_self' (x : D) : x * star x = algebraMap ℝ D (‖x‖ ^ 2) := by
  have h : star (x * star x) = x * star x := by rw [star_mul, star_star]
  rw [eq_algebraMap_re_of_star_eq h, re_mul_comm, re_star_mul_self]

theorem re_mul_star_self (x : D) : re (x * star x) = ‖x‖ ^ 2 := by
  rw [re_mul_comm, re_star_mul_self]

theorem algebraMap_injective' : Function.Injective (algebraMap ℝ D) := by
  intro r s h
  have := congrArg (fun x => re x) h
  simpa [re_algebraMap] using this

theorem star_smul' (r : ℝ) (x : D) : star (r • x) = r • star x := by
  rw [Algebra.smul_def, star_mul, star_algebraMap', Algebra.smul_def, Algebra.commutes]

/-- The involution as a real-linear map. -/
noncomputable def starLin : D →ₗ[ℝ] D where
  toFun := star
  map_add' := star_add
  map_smul' := star_smul'

omit [StarRing D] [AssocScalar D] in
theorem smul_eq_mul_algebraMap (r : ℝ) (x : D) : r • x = x * algebraMap ℝ D r := by
  rw [Algebra.smul_def, Algebra.commutes]

end ProjectiveFaces.Assoc
