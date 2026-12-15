module

public import ProjectiveFaces.ModelFaces.Plane
public import ProjectiveFaces.Spectral.Main
public import ProjectiveFaces.Herm.Matrix

/-!
# Real symmetric matrices of order three inside the coefficient matrices

The body `St 3 1` consists of the positive semidefinite real symmetric matrices of order three
and trace one. Its elements are coefficient matrices whose entries are real. This file transports
the elementary facts used in the example of the projection (Remark 3.3) to ordinary real matrices:

* `realMat` embeds real `3 × 3` matrices entrywise; `realMat_mem_St` describes `St 3 1` through
  the real quadratic form and the trace;
* a positive semidefinite real matrix has nonnegative diagonal, and a zero diagonal entry forces
  its row and column to vanish (`psd_diag_nonneg`, `psd_row_zero`);
* the explicit matrices used later: the diagonal unit projectors `eDiag i`, the projector `projA`
  onto `(1,1,0)` and the projector `projR` onto `(1,-1,0)`.
-/

@[expose] public section

namespace ProjectiveFaces.ProjExample

open ProjectiveFacesTargets ProjectiveFaces.Herm ProjectiveFaces.Spectral ProjectiveFaces.ModelFaces
open Matrix

/-- The real `3 × 3` matrices, entrywise embedded as coefficient matrices with real entries. -/
noncomputable def realMat : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Mat 3 := matMap matReal

theorem realMat_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    realMat M i j = ((⟨M i j, 0, 0, 0⟩ : Quaternion ℝ), (0 : Quaternion ℝ)) := rfl

@[simp] theorem re_real (r : ℝ) : ProjectiveFaces.Assoc.re r = r := rfl

theorem realMat_injective : Function.Injective realMat := matMap_injective matReal

/-- The pair `(3, 1)` is allowed. -/
theorem allowed31 : Allowed 3 1 := Or.inl ⟨by norm_num, Or.inl rfl⟩

/-- Membership of an embedded real matrix in `St 3 1`: symmetric, positive semidefinite and of
trace one. -/
theorem realMat_mem_St (M : Matrix (Fin 3) (Fin 3) ℝ) :
    realMat M ∈ St 3 1 ↔
      M.IsHermitian ∧ (∀ x : Fin 3 → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x)) ∧ M.trace = 1 := by
  rw [realMat, matMap_mem_St_iff matReal (by norm_num)]
  simp only [ProjectiveFaces.Assoc.posCone, Set.mem_ofPred_eq, star_trivial]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- Membership of an embedded real matrix in the positive cone. -/
theorem realMat_mem_posCone (M : Matrix (Fin 3) (Fin 3) ℝ) :
    realMat M ∈ PosCone 3 1 ↔ M.IsHermitian ∧ ∀ x : Fin 3 → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  rw [realMat, matMap_mem_posCone_iff matReal (by norm_num)]
  simp only [ProjectiveFaces.Assoc.posCone, Set.mem_ofPred_eq, star_trivial]
  rfl

theorem htr_realMat (M : Matrix (Fin 3) (Fin 3) ℝ) : htr (realMat M) = M.trace :=
  htr_matMap matReal M

/-- Every element of `Herm 3 1` is an embedded real matrix. -/
theorem exists_realMat {A : Mat 3} (hA : A ∈ Herm 3 1) : ∃ M, realMat M = A :=
  exists_matMap matReal hA.1

theorem quad_expand (M : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    x ⬝ᵥ (M *ᵥ x) = ∑ i, ∑ j, x i * M i j * x j := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Diagonal entries of a positive semidefinite real matrix are nonnegative. -/
theorem psd_diag_nonneg {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : ∀ x : Fin 3 → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x))
    (i : Fin 3) : 0 ≤ M i i := by
  have h := hM (fun k => if k = i then 1 else 0)
  rw [quad_expand] at h
  simpa [Fin.sum_univ_three, ite_mul, mul_ite] using h

/-- A zero diagonal entry of a positive semidefinite real symmetric matrix forces its row to
vanish. -/
theorem psd_row_zero {M : Matrix (Fin 3) (Fin 3) ℝ} (hH : M.IsHermitian)
    (hM : ∀ x : Fin 3 → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x)) {i : Fin 3} (hi : M i i = 0) (j : Fin 3) :
    M i j = 0 := by
  have hsym : ∀ a b, M b a = M a b := fun a b => by
    simpa using congrFun (congrFun hH a) b
  by_cases hij : i = j
  · subst hij; exact hi
  have key : ∀ t : ℝ, 0 ≤ 2 * t * M i j + M j j := by
    intro t
    have h := hM (fun k => if k = i then t else if k = j then 1 else 0)
    rw [quad_expand] at h
    fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_three] <;> nlinarith [hsym 0 1, hsym 0 2, hsym 1 2]
  by_contra hne
  have := key (-(M j j + 1) / (2 * M i j))
  field_simp at this
  linarith

theorem psd_col_zero {M : Matrix (Fin 3) (Fin 3) ℝ} (hH : M.IsHermitian)
    (hM : ∀ x : Fin 3 → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x)) {i : Fin 3} (hi : M i i = 0) (j : Fin 3) :
    M j i = 0 := by
  have : M j i = M i j := by simpa using (congrFun (congrFun hH i) j)
  rw [this]; exact psd_row_zero hH hM hi j

/-! ### The explicit matrices -/

/-- The projector onto the `i`-th coordinate axis. -/
noncomputable def eDiag (i : Fin 3) : Mat 3 := realMat (Matrix.of fun a b => if a = i ∧ b = i then 1 else 0)

/-- The projector onto the line spanned by `(1, 1, 0)`. -/
noncomputable def projA : Mat 3 := realMat !![1/2, 1/2, 0; 1/2, 1/2, 0; 0, 0, 0]

/-- The projector onto the line spanned by `(1, -1, 0)`. -/
noncomputable def projR : Mat 3 := realMat !![1/2, -1/2, 0; -1/2, 1/2, 0; 0, 0, 0]

/-- Pairing of an embedded real matrix with a real symmetric one is the trace of the product. -/
theorem hinner_realMat {M N : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsHermitian) (hN : N.IsHermitian) :
    hinner (realMat M) (realMat N) = ∑ i, ∑ j, M i j * N j i := by
  rw [realMat, hinner_matMap matReal hM hN, ProjectiveFaces.Assoc.tracePair_apply]
  simp [Matrix.trace, Matrix.mul_apply]

theorem isHermitian_diag (i : Fin 3) :
    (Matrix.of fun a b => if a = i ∧ b = i then (1 : ℝ) else 0).IsHermitian := by
  ext a b; simp [Matrix.conjTranspose_apply, and_comm]

theorem hinner_eDiag {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsHermitian) (i : Fin 3) :
    hinner (realMat M) (eDiag i) = M i i := by
  rw [eDiag, hinner_realMat hM (isHermitian_diag i)]
  fin_cases i <;> simp [Fin.sum_univ_three]

theorem eDiag_mem_idem (i : Fin 3) : eDiag i ∈ Idem 3 1 := by
  rw [eDiag, realMat, matMap_mem_idem_iff]
  refine ⟨isHermitian_diag i, ?_, ?_⟩
  · ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]
  · fin_cases i <;> simp [Matrix.trace]

theorem projA_mem_idem : projA ∈ Idem 3 1 := by
  rw [projA, realMat, matMap_mem_idem_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.conjTranspose_apply]
  · ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · simp [Matrix.trace, Fin.sum_univ_three]; norm_num

theorem projR_mem_idem : projR ∈ Idem 3 1 := by
  rw [projR, realMat, matMap_mem_idem_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.conjTranspose_apply]
  · ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · simp [Matrix.trace, Fin.sum_univ_three]; norm_num

/-! ### Setting the first row and column to zero -/

/-- The real matrix with first row and first column set to zero. -/
def zeroFirstR (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if i = 0 ∨ j = 0 then 0 else M i j

/-- The linear map setting the first row and the first column of a matrix to zero. -/
noncomputable def zeroFirst : Mat 3 →ₗ[ℝ] Mat 3 where
  toFun A := Matrix.of fun i j => if i = 0 ∨ j = 0 then 0 else A i j
  map_add' A B := Matrix.ext fun i j => by
    simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' r A := Matrix.ext fun i j => by
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]; split_ifs <;> simp

theorem zeroFirst_realMat (M : Matrix (Fin 3) (Fin 3) ℝ) :
    zeroFirst (realMat M) = realMat (zeroFirstR M) := Matrix.ext fun i j => by
  simp only [zeroFirst, zeroFirstR, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, realMat,
    matMap_apply]
  split_ifs <;> simp

/-- The map induced by `zeroFirst` on the lifted space `ℝ × Mat 3`: the new height is the trace
of the matrix with first row and column removed, `(s, A) ↦ (tr (Z A), Z A)`. On the span of the
cone over `St 3 1` the height is the trace, so this is the map `Z` of the matrix space. -/
noncomputable def zeroFirstLift : ℝ × Mat 3 →ₗ[ℝ] ℝ × Mat 3 :=
  LinearMap.prod ((htrL 3).comp (zeroFirst.comp (LinearMap.snd ℝ ℝ (Mat 3))))
    (zeroFirst.comp (LinearMap.snd ℝ ℝ (Mat 3)))

theorem zeroFirstLift_apply (z : ℝ × Mat 3) : zeroFirstLift z = (htr (zeroFirst z.2), zeroFirst z.2) :=
  rfl

/-! ### The point, the two line faces and the two projectors of the example -/

/-- The centre: the projector onto the first coordinate axis. -/
noncomputable def centre : Mat 3 := eDiag 0

/-- The line face of `St 3 1` on the second and third axes: the trace-one positive matrices
orthogonal to the centre. -/
noncomputable def baseFace : Set (Mat 3) := lineSet 3 1 centre

/-- The line face of `St 3 1` on the plane `v₁ = v₂`: the trace-one positive matrices orthogonal
to the projector onto `(1, -1, 0)`. -/
noncomputable def planeFace : Set (Mat 3) := lineSet 3 1 projR

end ProjectiveFaces.ProjExample
