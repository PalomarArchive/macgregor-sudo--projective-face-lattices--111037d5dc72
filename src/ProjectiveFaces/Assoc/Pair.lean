/-
The real trace pairing on Hermitian matrices over `ℝ`, `ℂ` and `ℍ[ℝ]`.

`⟨A, B⟩ = Re tr (A B)` is a symmetric real bilinear form, positive definite on Hermitian
matrices, for which the cone of positive Hermitian matrices is self-dual; on a Hermitian
square it gives `⟨x x*, A⟩ = Re (x* (A x))`.  The real dimension of the Hermitian matrices of
order `n` over a scalar algebra of real dimension `d` is `n + d n (n - 1) / 2`.
-/
module

public import ProjectiveFaces.Assoc.Positive

@[expose] public section

namespace ProjectiveFaces.Assoc

open Matrix

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [StarRing D] [AssocScalar D]
variable {n : ℕ}

/-- The real trace pairing `⟨A, B⟩ = Re tr (A B)` as a real bilinear form. -/
noncomputable def tracePair : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) D) :=
  LinearMap.mk₂ ℝ (fun A B => re (trace (A * B)))
    (fun A A' B => by rw [Matrix.add_mul, trace_add, map_add])
    (fun r A B => by rw [Matrix.smul_mul, trace_smul, map_smul, smul_eq_mul])
    (fun A B B' => by rw [Matrix.mul_add, trace_add, map_add])
    (fun r A B => by rw [Matrix.mul_smul, trace_smul, map_smul, smul_eq_mul])

theorem tracePair_apply (A B : Matrix (Fin n) (Fin n) D) :
    tracePair A B = re (trace (A * B)) := rfl

/-- The trace pairing is symmetric. -/
theorem tracePair_comm (A B : Matrix (Fin n) (Fin n) D) : tracePair A B = tracePair B A :=
  re_trace_mul_comm A B

/-- On a Hermitian matrix the pairing is the sum of the squared entry norms. -/
theorem tracePair_self_of_isHermitian {A : Matrix (Fin n) (Fin n) D} (hA : A.IsHermitian) :
    tracePair A A = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  simp only [tracePair_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hA.apply j i, re_mul_star_self]

/-- The trace pairing is positive definite on Hermitian matrices. -/
theorem tracePair_pos {A : Matrix (Fin n) (Fin n) D} (hA : A.IsHermitian) (h : A ≠ 0) :
    0 < tracePair A A := by
  rw [tracePair_self_of_isHermitian hA]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg _) fun h0 => h ?_
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg _).mp h0.symm
  ext i j
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp
    (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)
  simpa using h2

/-- `⟨x x*, A⟩ = Re (x* (A x))`. -/
theorem tracePair_vecMulVec (x : Fin n → D) (A : Matrix (Fin n) (Fin n) D) :
    tracePair (vecMulVec x (star x)) A = re (star x ⬝ᵥ (A *ᵥ x)) := by
  simp only [tracePair_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Pi.star_apply, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc, re_mul_comm, mul_assoc]

/-- The cone of positive Hermitian matrices. -/
def posCone (n : ℕ) (D : Type*) [NormedRing D] [NormedAlgebra ℝ D] [StarRing D]
    [AssocScalar D] : Set (Matrix (Fin n) (Fin n) D) :=
  {A | A.IsHermitian ∧ ∀ x : Fin n → D, 0 ≤ re (star x ⬝ᵥ (A *ᵥ x))}

/-- **Self-duality** of the positive cone for the trace pairing: a Hermitian `A` is positive
iff `⟨A, B⟩ ≥ 0` for every positive `B`.  Paper Lemma 2.7, associative cases (self-dual
pairing; compare J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Proposition III.1.5
for Euclidean Jordan algebras). -/
theorem posCone_selfDual [FiniteDimensional ℝ D] [Nontrivial D] {A : Matrix (Fin n) (Fin n) D}
    (hA : A.IsHermitian) : A ∈ posCone n D ↔ ∀ B ∈ posCone n D, 0 ≤ tracePair A B := by
  constructor
  · rintro ⟨-, hApos⟩ B ⟨hB, hBpos⟩
    obtain ⟨m, x, rfl⟩ := ((posForm_tfae hB).out 1 3).mp hBpos
    rw [map_sum]
    exact Finset.sum_nonneg fun k _ => by
      rw [tracePair_comm, tracePair_vecMulVec]; exact hApos (x k)
  · intro h
    refine ⟨hA, fun x => ?_⟩
    have := h (vecMulVec x (star x)) ⟨isHermitian_vecMulVec x, posForm_vecMulVec x⟩
    rwa [tracePair_comm, tracePair_vecMulVec] at this

/-- The Hermitian matrices as a real subspace. -/
def hermSubmodule (n : ℕ) (D : Type*) [NormedRing D] [NormedAlgebra ℝ D] [StarRing D]
    [AssocScalar D] : Submodule ℝ (Matrix (Fin n) (Fin n) D) where
  carrier := {A | A.IsHermitian}
  add_mem' := Matrix.IsHermitian.add
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' r A hA := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, star_smul', hA.apply]

/-- Coordinates on the Hermitian matrices: real diagonal and strict upper triangle. -/
noncomputable def hermCoords :
    hermSubmodule n D ≃ₗ[ℝ] (Fin n → ℝ) × ({p : Fin n × Fin n // p.1 < p.2} → D) where
  toFun A := (fun i => re (A.1 i i), fun p => A.1 p.1.1 p.1.2)
  map_add' A B := by ext <;> simp
  map_smul' r A := by ext <;> simp
  invFun rz := ⟨Matrix.of fun a b =>
      if h : a < b then rz.2 ⟨(a, b), h⟩
      else if h' : b < a then star (rz.2 ⟨(b, a), h'⟩) else algebraMap ℝ D (rz.1 a), by
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hab : a < b
    · simp [hab, lt_asymm hab]
    · by_cases hba : b < a
      · simp [hab, hba]
      · have : a = b := le_antisymm (not_lt.mp hba) (not_lt.mp hab)
        subst this
        simp [star_algebraMap']⟩
  left_inv A := by
    obtain ⟨A, hA⟩ := A
    apply Subtype.ext
    ext a b
    simp only [Matrix.of_apply]
    by_cases hab : a < b
    · simp [hab]
    · by_cases hba : b < a
      · simp only [hab, hba, dite_false, dite_true]; exact hA.apply a b
      · have : a = b := le_antisymm (not_lt.mp hba) (not_lt.mp hab)
        subst this
        simp only [lt_irrefl, dite_false]
        exact (eq_algebraMap_re_of_star_eq (hA.apply a a)).symm
  right_inv rz := by
    obtain ⟨r, z⟩ := rz
    refine Prod.ext (funext fun i => ?_) (funext fun p => ?_)
    · simp [re_algebraMap]
    · simp [p.2]

private theorem two_mul_card_lt (n : ℕ) :
    2 * Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) := by
  classical
  rw [Fintype.card_subtype]
  set s := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
  set s' := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1)
  have hss' : s.card = s'.card :=
    Finset.card_nbij' Prod.swap Prod.swap (by intro p hp; simp_all [s, s'])
      (by intro p hp; simp_all [s, s']) (by intro p _; simp) (by intro p _; simp)
  have hunion : s ∪ s' = (Finset.univ : Finset (Fin n)).offDiag := by
    ext p
    simp only [s, s', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag]
    exact ne_iff_lt_or_gt.symm
  have hdisj : Disjoint s s' :=
    Finset.disjoint_filter.mpr fun p _ h1 h2 => lt_asymm h1 h2
  have h := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, ← hss'] at h
  change 2 * s.card = _
  rw [Nat.mul_sub_one]
  omega

/-- **Real dimension of the Hermitian matrices**: `2 dim = 2 n + d n (n - 1)` where
`d = dim_ℝ D`, that is `dim = n + d n (n - 1) / 2`. -/
theorem finrank_hermSubmodule [FiniteDimensional ℝ D] :
    2 * Module.finrank ℝ (hermSubmodule n D) =
      2 * n + Module.finrank ℝ D * (n * (n - 1)) := by
  rw [(hermCoords (n := n) (D := D)).finrank_eq, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [mul_add, ← two_mul_card_lt n]
  ring

open Quaternion in
/-- Real dimension of the Hermitian matrices over `ℝ`, `ℂ` and `ℍ[ℝ]` (`d = 1, 2, 4`). -/
theorem finrank_hermSubmodule_real_complex_quaternion :
    2 * Module.finrank ℝ (hermSubmodule n ℝ) = 2 * n + 1 * (n * (n - 1)) ∧
    2 * Module.finrank ℝ (hermSubmodule n ℂ) = 2 * n + 2 * (n * (n - 1)) ∧
    2 * Module.finrank ℝ (hermSubmodule n ℍ[ℝ]) = 2 * n + 4 * (n * (n - 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_hermSubmodule, Module.finrank_self]
  · rw [finrank_hermSubmodule, Complex.finrank_real_complex]
  · rw [finrank_hermSubmodule, Quaternion.finrank_eq_four]

end ProjectiveFaces.Assoc
