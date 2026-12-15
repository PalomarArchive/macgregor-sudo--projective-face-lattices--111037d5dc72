module

public import ProjectiveFaces.ModelFacesN.Positive
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The faces of the matrix models are the subspaces of `Dⁿ`

For `D = ℝ, ℂ, ℍ` and every `n`, the faces of the set `stA n D` of positive semidefinite
Hermitian matrices of trace one correspond to the subspaces of `Dⁿ`. Here a subspace is a left
subspace of row vectors, `W : Submodule D (Fin n → D)`; under `y ↦ star y` these are the right
subspaces of column vectors used in the paper. The face of `W` (`faceOf W`) consists of the
states all of whose rows lie in `W` (`mem_faceOf`), equivalently the states that annihilate the
orthogonal complement `perp W` (`faceOfKer`). The map `W ↦ faceOf W` is an order isomorphism from
the subspace lattice onto the faces ordered by inclusion (`faceIsoA`).

Proof. For a face `F` let `kerOfFace F` be the common row kernel of its members. A member `C` of
`F` with minimal kernel has kernel `kerOfFace F`, since the kernel of a midpoint is the
intersection of the kernels. Every state `B` annihilating that kernel lies in `F`
(`mem_face_of_ker`), so `F` is recovered from `kerOfFace F`; conversely a functional separating a
vector from a subspace gives a rank-one state proving that the common kernel of the face of a
subspace `K` is exactly `K`.

Reference: E. M. Alfsen and F. W. Shultz, *State spaces of operator algebras*, Birkhäuser 2001,
Chapter 4 (faces of state spaces of matrix algebras correspond to projections); the paper's
remark after Definition 2.6.
-/

@[expose] public section

namespace ProjectiveFaces.ModelFacesN

open Matrix ProjectiveFaces.Assoc

set_option linter.unusedSectionVars false

variable {D : Type} [NormedDivisionRing D] [NormedAlgebra ℝ D] [StarRing D] [AssocScalar D]
  [FiniteDimensional ℝ D] {n : ℕ}

/-! ### Row kernels and orthogonal complements -/

/-- Right multiplication `y ↦ y A` of row vectors, a left-linear map. -/
def rowMap (A : Matrix (Fin n) (Fin n) D) : (Fin n → D) →ₗ[D] (Fin n → D) where
  toFun y := y ᵥ* A
  map_add' y z := by simp only [Matrix.add_vecMul]
  map_smul' c y := by simp only [Matrix.smul_vecMul, RingHom.id_apply]

/-- The left kernel `{y | y A = 0}` of a matrix. -/
def rowKer (A : Matrix (Fin n) (Fin n) D) : Submodule D (Fin n → D) := LinearMap.ker (rowMap A)

theorem mem_rowKer {A : Matrix (Fin n) (Fin n) D} {y : Fin n → D} :
    y ∈ rowKer A ↔ y ᵥ* A = 0 := LinearMap.mem_ker

theorem mem_rowKer_iff {A : Matrix (Fin n) (Fin n) D} (hA : A.IsHermitian) {y : Fin n → D} :
    y ∈ rowKer A ↔ A *ᵥ star y = 0 := by
  rw [mem_rowKer]
  have : y ᵥ* A = star (A *ᵥ star y) := by rw [star_mulVec, star_star, hA.eq]
  rw [this, star_eq_zero]

/-- The orthogonal complement `{z | y · z* = 0 for all y ∈ K}` of a subspace of row vectors, for
the standard Hermitian form. -/
def perp (K : Submodule D (Fin n → D)) : Submodule D (Fin n → D) where
  carrier := {z | ∀ y ∈ K, y ⬝ᵥ star z = 0}
  add_mem' := by
    intro a b ha hb y hy
    rw [star_add, dotProduct_add, ha y hy, hb y hy, add_zero]
  zero_mem' := by intro y _; simp
  smul_mem' := by
    intro c z hz y hy
    have : y ⬝ᵥ star (c • z) = (y ⬝ᵥ star z) * star c := by
      simp only [dotProduct, Finset.sum_mul, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
        star_mul, mul_assoc]
    show y ⬝ᵥ star (c • z) = 0
    rw [this, hz y hy, zero_mul]

theorem mem_perp {K : Submodule D (Fin n → D)} {z : Fin n → D} :
    z ∈ perp K ↔ ∀ y ∈ K, y ⬝ᵥ star z = 0 := Iff.rfl

theorem perp_anti {K K' : Submodule D (Fin n → D)} (h : K ≤ K') : perp K' ≤ perp K :=
  fun _ hz y hy => hz y (h hy)

/-- A left-linear functional on row vectors is `z ↦ z · x` for a column `x`. -/
theorem functional_eq (f : (Fin n → D) →ₗ[D] D) (z : Fin n → D) :
    f z = z ⬝ᵥ (fun j => f (fun k => if j = k then 1 else 0)) := by
  classical
  conv_lhs => rw [pi_eq_sum_univ z]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct]

/-- **Separation.** A vector outside a subspace `K` is detected by a column annihilated by `K`. -/
theorem exists_sep {K : Submodule D (Fin n → D)} {y : Fin n → D} (hy : y ∉ K) :
    ∃ x : Fin n → D, (∀ k ∈ K, k ⬝ᵥ x = 0) ∧ y ⬝ᵥ x ≠ 0 := by
  obtain ⟨f, hfy, hK⟩ := Submodule.exists_le_ker_of_notMem hy
  refine ⟨fun j => f (fun k => if j = k then 1 else 0), fun k hk => ?_, ?_⟩
  · rw [← functional_eq]; exact hK hk
  · rw [← functional_eq]; exact hfy

theorem perp_perp (K : Submodule D (Fin n → D)) : perp (perp K) = K := by
  refine le_antisymm (fun y hy => ?_) (fun y hy z hz => ?_)
  · by_contra hyK
    obtain ⟨x, hxK, hyx⟩ := exists_sep hyK
    have hz : star x ∈ perp K := fun k hk => by rw [star_star]; exact hxK k hk
    have := hy (star x) hz
    rw [star_dotProduct, star_star, star_eq_zero] at this
    exact hyx this
  · have h := hz y hy
    have : z ⬝ᵥ star y = star (y ⬝ᵥ star z) := by
      conv_lhs => rw [← star_star z]
      rw [star_dotProduct, star_star]
    rw [this, h, star_zero]

/-! ### Faces from kernels -/

theorem stA_combo {A B : Matrix (Fin n) (Fin n) D} (hA : A ∈ stA n D) (hB : B ∈ stA n D)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : a • A + b • B ∈ stA n D := by
  refine ⟨⟨(isHermitian_smul_real hA.1.1 a).add (isHermitian_smul_real hB.1.1 b), fun x => ?_⟩,
    ?_⟩
  · show 0 ≤ hermForm (a • A + b • B) x
    rw [hermForm_add, hermForm_smul, hermForm_smul]
    exact add_nonneg (mul_nonneg ha (hA.1.2 x)) (mul_nonneg hb (hB.1.2 x))
  · rw [trace_add, map_add, re_trace_smul, re_trace_smul, hA.2, hB.2, mul_one, mul_one, hab]

theorem convex_stA : Convex ℝ (stA n D) :=
  fun _ hA _ hB _ _ ha hb hab => stA_combo hA hB ha hb hab

/-- In a positive combination of positive matrices, a vector killed by the combination is
killed by each term. -/
theorem mulVec_eq_zero_of_combo {A B : Matrix (Fin n) (Fin n) D} (hA : A ∈ posCone n D)
    (hB : B ∈ posCone n D) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {x : Fin n → D}
    (h : (a • A + b • B) *ᵥ x = 0) : A *ᵥ x = 0 := by
  refine mulVec_eq_zero_of_hermForm hA ?_
  have h0 : hermForm (a • A + b • B) x = 0 := by simp [hermForm, h]
  rw [hermForm_add, hermForm_smul, hermForm_smul] at h0
  have h1 := hA.2 x
  have h2 := hB.2 x
  have : a * hermForm A x = 0 := by
    simp only [hermForm] at *; nlinarith [mul_nonneg hb h2, mul_nonneg ha.le h1]
  exact (mul_eq_zero.1 this).resolve_left ha.ne'

/-- The states annihilating a subspace `K` of row vectors: `K` lies in their left kernel. -/
def faceOfKer (K : Submodule D (Fin n → D)) : Set (Matrix (Fin n) (Fin n) D) :=
  {A | A ∈ stA n D ∧ K ≤ rowKer A}

theorem faceOfKer_anti {K K' : Submodule D (Fin n → D)} (h : K ≤ K') :
    faceOfKer K' ⊆ faceOfKer K := fun _ hA => ⟨hA.1, h.trans hA.2⟩

theorem faceOfKer_isFace (K : Submodule D (Fin n → D)) :
    Convex ℝ (faceOfKer K) ∧ IsExtreme ℝ (stA n D) (faceOfKer K) := by
  refine ⟨fun A hA B hB a b ha hb hab => ⟨stA_combo hA.1 hB.1 ha hb hab, fun y hy => ?_⟩,
    ⟨fun _ hA => hA.1, fun A hA B hB M hM hseg => ⟨hA, fun y hy => ?_⟩⟩⟩
  · have h1 : y ᵥ* A = 0 := mem_rowKer.1 (hA.2 hy)
    have h2 : y ᵥ* B = 0 := mem_rowKer.1 (hB.2 hy)
    rw [mem_rowKer]
    rw [vecMul_add, vecMul_smul, vecMul_smul, h1, h2, smul_zero, smul_zero, add_zero]
  · obtain ⟨a, b, ha, hb, -, rfl⟩ := hseg
    have hMh : (a • A + b • B).IsHermitian :=
      (isHermitian_smul_real hA.1.1 a).add (isHermitian_smul_real hB.1.1 b)
    have hk := (mem_rowKer_iff hMh).1 (hM.2 hy)
    exact (mem_rowKer_iff hA.1.1).2 (mulVec_eq_zero_of_combo hA.1 hB.1 ha hb.le hk)

/-- The common left kernel of a set of matrices. -/
def kerOfFace (F : Set (Matrix (Fin n) (Fin n) D)) : Submodule D (Fin n → D) :=
  ⨅ (A : Matrix (Fin n) (Fin n) D) (_ : A ∈ F), rowKer A

theorem kerOfFace_le {F : Set (Matrix (Fin n) (Fin n) D)} {A : Matrix (Fin n) (Fin n) D}
    (hA : A ∈ F) : kerOfFace F ≤ rowKer A :=
  iInf₂_le A hA

theorem kerOfFace_anti {F G : Set (Matrix (Fin n) (Fin n) D)} (h : F ⊆ G) :
    kerOfFace G ≤ kerOfFace F :=
  le_iInf₂ fun _ hA => kerOfFace_le (h hA)

/-- The common kernel of the face of `K` is `K`. -/
theorem kerOfFace_faceOfKer (K : Submodule D (Fin n → D)) : kerOfFace (faceOfKer K) = K := by
  refine le_antisymm (fun y hy => ?_) (le_iInf₂ fun A hA => hA.2)
  by_contra hyK
  obtain ⟨x, hxK, hyx⟩ := exists_sep hyK
  have hx0 : x ≠ 0 := by rintro rfl; exact hyx (dotProduct_zero y)
  have hsq : sqNorm x ≠ 0 := fun h => hx0 (sqNorm_eq_zero_iff.1 h)
  set A := (sqNorm x)⁻¹ • vecMulVec x (star x)
  have hA : A ∈ stA n D := by
    refine ⟨⟨isHermitian_smul_real (isHermitian_vecMulVec x) _, fun z => ?_⟩, ?_⟩
    · show 0 ≤ hermForm A z
      rw [hermForm_smul]
      exact mul_nonneg (inv_nonneg.2 (sqNorm_nonneg x)) (posForm_vecMulVec x z)
    · rw [re_trace_smul]
      have : re (trace (vecMulVec x (star x))) = sqNorm x := by
        have h := tracePair_vecMulVec x 1
        rw [tracePair_apply, mul_one, one_mulVec, re_star_dotProduct_self] at h
        exact h
      rw [this, inv_mul_cancel₀ hsq]
  have hrow : ∀ z : Fin n → D, z ᵥ* A = (sqNorm x)⁻¹ • ((z ⬝ᵥ x) • star x) := fun z => by
    rw [vecMul_smul, vecMul_vecMulVec]
  have hAK : A ∈ faceOfKer K := ⟨hA, fun k hk => by
    rw [mem_rowKer]
    rw [hrow, hxK k hk, zero_smul, smul_zero]⟩
  have hyA : y ᵥ* A = 0 := mem_rowKer.1 (kerOfFace_le hAK hy)
  rw [hrow, smul_eq_zero, smul_eq_zero, star_eq_zero] at hyA
  rcases hyA with h | h | h
  · exact inv_ne_zero hsq h
  · exact hyx h
  · exact hx0 h

/-- A face is recovered from its common kernel. -/
theorem faceOfKer_kerOfFace {F : Set (Matrix (Fin n) (Fin n) D)}
    (hF : Convex ℝ F ∧ IsExtreme ℝ (stA n D) F) : faceOfKer (kerOfFace F) = F := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨A0, hA0⟩
  · have htop : kerOfFace (∅ : Set (Matrix (Fin n) (Fin n) D)) = ⊤ := by simp [kerOfFace]
    rw [htop]
    refine Set.eq_empty_iff_forall_notMem.2 fun A hA => ?_
    have h0 : A = 0 := by
      ext i j
      have := congrFun (mem_rowKer.1 (hA.2 (Submodule.mem_top (x := Pi.single i 1)))) j
      simpa [vecMul, dotProduct, Pi.single_apply] using this
    have := hA.1.2
    rw [h0, trace_zero, map_zero] at this
    exact zero_ne_one this
  obtain ⟨_, ⟨C, hC, rfl⟩, hmin⟩ :=
    WellFounded.has_min wellFounded_lt (rowKer '' F) ⟨_, A0, hA0, rfl⟩
  have hCle : ∀ A ∈ F, rowKer C ≤ rowKer A := by
    intro A hA
    set M := (1 / 2 : ℝ) • C + (1 / 2 : ℝ) • A
    have hM : M ∈ F := hF.1 hC hA (by norm_num) (by norm_num) (by norm_num)
    have hCs := hF.2.1 hC
    have hAs := hF.2.1 hA
    have hMh : M.IsHermitian :=
      (isHermitian_smul_real hCs.1.1 _).add (isHermitian_smul_real hAs.1.1 _)
    have hMC : rowKer M ≤ rowKer C := fun y hy => (mem_rowKer_iff hCs.1.1).2
      (mulVec_eq_zero_of_combo hCs.1 hAs.1 (by norm_num) (by norm_num)
        ((mem_rowKer_iff hMh).1 hy))
    have hMA : rowKer M ≤ rowKer A := fun y hy => by
      have hk0 := (mem_rowKer_iff hMh).1 hy
      have hk : ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • C) *ᵥ star y = 0 := by
        rw [add_comm]; exact hk0
      exact (mem_rowKer_iff hAs.1.1).2
        (mulVec_eq_zero_of_combo hAs.1 hCs.1 (by norm_num) (by norm_num) hk)
    have heq : rowKer M = rowKer C := by
      by_contra hne
      exact hmin _ ⟨M, hM, rfl⟩ (lt_of_le_of_ne hMC hne)
    exact heq ▸ hMA
  have hker : kerOfFace F = rowKer C := le_antisymm (kerOfFace_le hC) (le_iInf₂ hCle)
  refine Set.Subset.antisymm (fun B hB => ?_) (fun A hA => ⟨hF.2.1 hA, kerOfFace_le hA⟩)
  have hCs := hF.2.1 hC
  refine mem_face_of_ker hF.2 hC hB.1 fun x hx => ?_
  have hx' : star x ∈ rowKer C := (mem_rowKer_iff hCs.1.1).2 (by rw [star_star]; exact hx)
  have := (mem_rowKer_iff hB.1.1.1).1 (hB.2 (hker ▸ hx'))
  rwa [star_star] at this

/-! ### The order isomorphism -/

/-- The faces of `stA n D`, ordered by inclusion. -/
abbrev FaceA (n : ℕ) (D : Type) [NormedDivisionRing D] [NormedAlgebra ℝ D] [StarRing D]
    [AssocScalar D] : Type :=
  {F : Set (Matrix (Fin n) (Fin n) D) // Convex ℝ F ∧ IsExtreme ℝ (stA n D) F}

/-- The face of a subspace `W` of row vectors: the states annihilating its orthogonal
complement. By `mem_faceOf` these are the states all of whose rows lie in `W`. -/
def faceOf (W : Submodule D (Fin n → D)) : Set (Matrix (Fin n) (Fin n) D) := faceOfKer (perp W)

/-- **States supported on a subspace.** A state lies in `faceOf W` iff every row of it lies in
`W` (equivalently, under `y ↦ star y`, every column lies in the corresponding right subspace). -/
theorem mem_faceOf {W : Submodule D (Fin n → D)} {A : Matrix (Fin n) (Fin n) D} :
    A ∈ faceOf W ↔ A ∈ stA n D ∧ ∀ y : Fin n → D, y ᵥ* A ∈ W := by
  constructor
  · rintro ⟨hA, hK⟩
    refine ⟨hA, fun y => ?_⟩
    rw [← perp_perp W]
    intro z hz
    rw [star_vecMul, hA.1.1.eq, dotProduct_mulVec, mem_rowKer.1 (hK hz), zero_dotProduct]
  · rintro ⟨hA, hW⟩
    refine ⟨hA, fun z hz => (mem_rowKer_iff hA.1.1).2 (mulVec_eq_zero_of_hermForm hA.1 ?_)⟩
    have h := hz _ (hW z)
    simp only [hermForm, star_star, dotProduct_mulVec, h, map_zero]

/-- **Faces of the matrix models.** For `D = ℝ, ℂ, ℍ`, `W ↦ faceOf W` is an order isomorphism from
the lattice of subspaces of `Dⁿ` onto the faces of the trace-one positive matrices. -/
noncomputable def faceIsoA : Submodule D (Fin n → D) ≃o FaceA n D where
  toFun W := ⟨faceOf W, faceOfKer_isFace _⟩
  invFun F := perp (kerOfFace F.1)
  left_inv W := by
    show perp (kerOfFace (faceOfKer (perp W))) = W
    rw [kerOfFace_faceOfKer, perp_perp]
  right_inv F := Subtype.ext (by
    show faceOfKer (perp (perp (kerOfFace F.1))) = F.1
    rw [perp_perp, faceOfKer_kerOfFace F.2])
  map_rel_iff' := by
    intro W W'
    show faceOfKer (perp W) ⊆ faceOfKer (perp W') ↔ W ≤ W'
    refine ⟨fun h => ?_, fun h => faceOfKer_anti (perp_anti h)⟩
    have := kerOfFace_anti h
    rw [kerOfFace_faceOfKer, kerOfFace_faceOfKer] at this
    have := perp_anti this
    rwa [perp_perp, perp_perp] at this

theorem faceIsoA_apply (W : Submodule D (Fin n → D)) : (faceIsoA W).1 = faceOf W := rfl

end ProjectiveFaces.ModelFacesN
