module

public import ProjectiveFaces.Assoc
public import Mathlib.Analysis.Convex.Extreme

/-!
# Kernels and comparison of positive matrices over `ℝ`, `ℂ`, `ℍ`

For the associative scalars `D = ℝ, ℂ, ℍ` (class `ProjectiveFaces.Assoc.AssocScalar`) and
positive semidefinite Hermitian matrices `A`, `B` of order `n`:

* `mulVec_eq_zero_of_hermForm`: if `x* A x = 0` (real part) then `A x = 0`;
* `hermForm_le_trace`: `x* B x ≤ tr B · |x|²`;
* `exists_hermForm_le`: if every vector killed by `A` is killed by `B`, then
  `x* B x ≤ c · x* A x` for some `c > 0` and all `x`;
* `mem_face_of_ker`: consequently, in the convex set `stA n D` of positive matrices of trace one,
  a face containing `A` contains every `B` whose kernel contains that of `A`.

These are the standard facts behind the description of the faces of the state space of a matrix
algebra (see E. M. Alfsen and F. W. Shultz, *State spaces of operator algebras*, Birkhäuser
2001, Chapter 4, and *Geometry of state spaces of operator algebras*, Birkhäuser 2003). The
proofs use the spectral theorem `ProjectiveFaces.Assoc.posForm_tfae`.
-/

@[expose] public section

namespace ProjectiveFaces.ModelFacesN

open Matrix ProjectiveFaces.Assoc

set_option linter.unusedSectionVars false

variable {D : Type} [NormedDivisionRing D] [NormedAlgebra ℝ D] [StarRing D] [AssocScalar D]
  [FiniteDimensional ℝ D] {n : ℕ}

/-- The trace-one positive matrices of order `n` over `D`. -/
def stA (n : ℕ) (D : Type) [NormedDivisionRing D] [NormedAlgebra ℝ D] [StarRing D]
    [AssocScalar D] : Set (Matrix (Fin n) (Fin n) D) :=
  {A | A ∈ posCone n D ∧ re (trace A) = 1}

theorem hermForm_add (A B : Matrix (Fin n) (Fin n) D) (x : Fin n → D) :
    hermForm (A + B) x = hermForm A x + hermForm B x := by
  simp [hermForm, add_mulVec, dotProduct_add, map_add]

theorem hermForm_smul (r : ℝ) (A : Matrix (Fin n) (Fin n) D) (x : Fin n → D) :
    hermForm (r • A) x = r * hermForm A x := by
  simp [hermForm, Matrix.smul_mulVec, dotProduct_smul, map_smul]

theorem hermForm_sub (A B : Matrix (Fin n) (Fin n) D) (x : Fin n → D) :
    hermForm (A - B) x = hermForm A x - hermForm B x := by
  simp [hermForm, sub_mulVec, dotProduct_sub, map_sub]

theorem re_trace_smul (r : ℝ) (A : Matrix (Fin n) (Fin n) D) :
    re (trace (r • A)) = r * re (trace A) := by
  rw [trace_smul, map_smul, smul_eq_mul]

theorem isHermitian_smul_real {A : Matrix (Fin n) (Fin n) D} (hA : A.IsHermitian) (r : ℝ) :
    (r • A).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, Matrix.smul_apply, star_smul']
  rw [← conjTranspose_apply, hA.eq]

/-- **Zero form, zero vector.** For a positive matrix `A`, `x* A x = 0` forces `A x = 0`. -/
theorem mulVec_eq_zero_of_hermForm {A : Matrix (Fin n) (Fin n) D} (hA : A ∈ posCone n D)
    {x : Fin n → D} (h : hermForm A x = 0) : A *ᵥ x = 0 := by
  obtain ⟨B, rfl⟩ : ∃ B : Matrix (Fin n) (Fin n) D, A = Bᴴ * B :=
    ((posForm_tfae hA.1).out 1 2).1 hA.2
  have : sqNorm (B *ᵥ x) = 0 := by rw [← re_dotProduct_conjTranspose_mul_self]; exact h
  rw [← mulVec_mulVec, sqNorm_eq_zero_iff.1 this, mulVec_zero]

theorem hermForm_nonneg {A : Matrix (Fin n) (Fin n) D} (hA : A ∈ posCone n D) (x : Fin n → D) :
    0 ≤ hermForm A x := hA.2 x

/-- The form of a diagonal matrix with real entries. -/
theorem re_dotProduct_diagonal (t : Fin n → ℝ) (y : Fin n → D) :
    re (star y ⬝ᵥ (diagonal (fun i => algebraMap ℝ D (t i)) *ᵥ y)) =
      ∑ i, t i * ‖y i‖ ^ 2 := by
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← Algebra.commutes, mul_assoc, star_mul_self', ← map_mul,
    re_algebraMap]

/-- A unitary change of coordinates preserves the squared norm. -/
theorem sqNorm_unitary {U : Matrix (Fin n) (Fin n) D} (hU : Uᴴ * U = 1) (y : Fin n → D) :
    sqNorm (U *ᵥ y) = sqNorm y := by
  rw [← re_star_dotProduct_self, ← re_star_dotProduct_self]
  have := star_mulVec_dotProduct_congr (1 : Matrix (Fin n) (Fin n) D) U y
  rw [one_mulVec, mul_one, hU, one_mulVec] at this
  rw [this]

/-- The form of `U diag(t) Uᴴ` in the coordinates `Uᴴ x`. -/
theorem hermForm_spectral {A U : Matrix (Fin n) (Fin n) D} {t : Fin n → ℝ} (hU1 : Uᴴ * U = 1)
    (hU2 : U * Uᴴ = 1) (hAU : A = U * diagonal (fun i => algebraMap ℝ D (t i)) * Uᴴ)
    (x : Fin n → D) :
    hermForm A x = ∑ i, t i * ‖(Uᴴ *ᵥ x) i‖ ^ 2 := by
  have hx : x = U *ᵥ (Uᴴ *ᵥ x) := by rw [mulVec_mulVec, hU2, one_mulVec]
  have h1 := star_mulVec_dotProduct_congr A U (Uᴴ *ᵥ x)
  rw [← hx, conjTranspose_mul_mul_eq_diagonal hU1 hAU] at h1
  rw [hermForm, h1, re_dotProduct_diagonal]

/-- **Trace bound.** For a positive `B`, `x* B x ≤ tr B · |x|²`. -/
theorem hermForm_le_trace {B : Matrix (Fin n) (Fin n) D} (hB : B ∈ posCone n D)
    (x : Fin n → D) : hermForm B x ≤ re (trace B) * sqNorm x := by
  obtain ⟨U, s, hU1, hU2, hBU, hs⟩ := ((posForm_tfae hB.1).out 1 4).1 hB.2
  have htr : re (trace B) = ∑ i, s i := by
    have h := re_trace_mul_comm (U * diagonal (fun i => algebraMap ℝ D (s i))) Uᴴ
    rw [← hBU, ← mul_assoc, hU1, one_mul, trace_diagonal, map_sum] at h
    rw [h]; simp only [re_algebraMap]
  have hx : x = U *ᵥ (Uᴴ *ᵥ x) := by rw [mulVec_mulVec, hU2, one_mulVec]
  have hsq : sqNorm x = sqNorm (Uᴴ *ᵥ x) := by
    conv_lhs => rw [hx]
    exact sqNorm_unitary hU1 _
  rw [hermForm_spectral hU1 hU2 hBU, htr, hsq, sqNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hs j) (Finset.mem_univ i)) (by positivity)

/-- **Comparison of positive matrices.** If every vector killed by the positive matrix `A` is
killed by the positive matrix `B`, then `x* B x ≤ c · x* A x` for some `c > 0`. -/
theorem exists_hermForm_le {A B : Matrix (Fin n) (Fin n) D} (hA : A ∈ posCone n D)
    (hB : B ∈ posCone n D) (hker : ∀ x, A *ᵥ x = 0 → B *ᵥ x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, hermForm B x ≤ c * hermForm A x := by
  classical
  obtain ⟨U, t, hU1, hU2, hAU, ht⟩ := ((posForm_tfae hA.1).out 1 4).1 hA.2
  obtain ⟨m, hm, hmt⟩ : ∃ m : ℝ, 0 < m ∧ ∀ i, t i ≠ 0 → m ≤ t i := by
    by_cases hS : (Finset.univ.filter fun i => t i ≠ 0).Nonempty
    · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ t hS
      refine ⟨t j, lt_of_le_of_ne (ht j) (Ne.symm (Finset.mem_filter.1 hj).2), fun i hi => ?_⟩
      exact hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
    · refine ⟨1, one_pos, fun i hi => absurd ⟨i, ?_⟩ hS⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
  set T := |re (trace B)|
  refine ⟨T / m + 1, by positivity, fun x => ?_⟩
  set y := Uᴴ *ᵥ x
  set y' : Fin n → D := fun i => if t i = 0 then 0 else y i
  set x' := U *ᵥ y'
  have hdiff : A *ᵥ (x - x') = 0 := by
    have hy : Uᴴ *ᵥ (x - x') = y - y' := by
      rw [mulVec_sub, mulVec_mulVec, hU1, one_mulVec]
    rw [hAU, ← mulVec_mulVec, ← mulVec_mulVec, hy]
    have : diagonal (fun i => algebraMap ℝ D (t i)) *ᵥ (y - y') = 0 := by
      ext i
      rw [mulVec_diagonal]
      by_cases hti : t i = 0
      · simp [hti]
      · simp [y', hti]
    rw [this, mulVec_zero]
  have hBd : B *ᵥ (x - x') = 0 := hker _ hdiff
  have hBx : hermForm B x = hermForm B x' := by
    have h := star_mulVec_dotProduct hB.1 (x - x') x'
    rw [hBd, star_zero, zero_dotProduct, star_sub, sub_dotProduct] at h
    have hBx' : B *ᵥ x = B *ᵥ x' := by
      rw [mulVec_sub, sub_eq_zero] at hBd; exact hBd
    simp only [hermForm]
    rw [hBx', eq_of_sub_eq_zero h.symm]
  have hsq : sqNorm x' = ∑ i, ‖y' i‖ ^ 2 := sqNorm_unitary hU1 y'
  have hAx : hermForm A x = ∑ i, t i * ‖y i‖ ^ 2 := hermForm_spectral hU1 hU2 hAU x
  have hsum : m * sqNorm x' ≤ hermForm A x := by
    rw [hsq, hAx, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hti : t i = 0
    · simp [y', hti]
    · simp only [y', hti, ite_false]
      exact mul_le_mul_of_nonneg_right (hmt i hti) (by positivity)
  have hA0 : 0 ≤ hermForm A x := hA.2 x
  have hx'0 : 0 ≤ sqNorm x' := sqNorm_nonneg _
  calc hermForm B x = hermForm B x' := hBx
    _ ≤ re (trace B) * sqNorm x' := hermForm_le_trace hB x'
    _ ≤ T * sqNorm x' := mul_le_mul_of_nonneg_right (le_abs_self _) hx'0
    _ = T / m * (m * sqNorm x') := by field_simp
    _ ≤ T / m * hermForm A x :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (T / m + 1) * hermForm A x := by nlinarith

/-- **Faces and kernels.** If a face `F` of `stA n D` contains `C`, and `B ∈ stA n D` kills every
vector killed by `C`, then `B ∈ F`: `C` lies in an open segment from `B` to another point of
`stA n D`. -/
theorem mem_face_of_ker {F : Set (Matrix (Fin n) (Fin n) D)} (hF : IsExtreme ℝ (stA n D) F)
    {C B : Matrix (Fin n) (Fin n) D} (hC : C ∈ F) (hB : B ∈ stA n D)
    (hker : ∀ x, C *ᵥ x = 0 → B *ᵥ x = 0) : B ∈ F := by
  have hCs : C ∈ stA n D := hF.1 hC
  obtain ⟨c, hc, hle⟩ := exists_hermForm_le hCs.1 hB.1 hker
  set C' := c⁻¹ • ((c + 1) • C - B)
  have hC' : C' ∈ stA n D := by
    refine ⟨⟨isHermitian_smul_real ((isHermitian_smul_real hCs.1.1 _).sub hB.1.1) _,
      fun x => ?_⟩, ?_⟩
    · show 0 ≤ hermForm C' x
      rw [hermForm_smul, hermForm_sub, hermForm_smul]
      have := hle x
      have := hCs.1.2 x
      have : 0 ≤ (c + 1) * hermForm C x - hermForm B x := by
        simp only [hermForm] at *; nlinarith
      positivity
    · rw [re_trace_smul, trace_sub, map_sub, re_trace_smul, hCs.2, hB.2]
      field_simp; ring
  have hseg : C ∈ openSegment ℝ B C' := by
    refine ⟨1 / (c + 1), c / (c + 1), by positivity, by positivity, by field_simp; ring, ?_⟩
    have h1 : c / (c + 1) * c⁻¹ = 1 / (c + 1) := by field_simp
    have h2 : 1 / (c + 1) * (c + 1) = 1 := by field_simp
    rw [smul_smul, h1, smul_sub, smul_smul, h2, one_smul]
    abel
  exact hF.2 hB hC' hC hseg

end ProjectiveFaces.ModelFacesN
