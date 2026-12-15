module

public import ProjectiveFaces.Spectral.Assoc

/-!
# Jordan automorphisms, and transitivity on frames in the associative models

`IsJordanAut g` says that a linear automorphism `g` of `Herm n d` preserves the Jordan product
and the trace. Given the spectral package, such a `g` also preserves the pairing `hinner`, the
trace-one idempotents, the positive cone and the trace-one section.

In the associative models (`D = ℝ, ℂ, ℍ`) any two Jordan frames are related by such an
automorphism: the frames are `uᵢ uᵢ*` and `vᵢ vᵢ*` for orthonormal bases `u`, `v` of `Dⁿ`, and
`S ↦ W S W*` with the unitary `W = V U*` carries one to the other.

Reference: the paper's Lemma 2.7(i), associative cases; J. Faraut and A. Korányi, *Analysis on
symmetric cones*, Oxford 1994, Theorem IV.2.5 (transitivity on Jordan frames).
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Spectral

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm Matrix

set_option linter.unusedSectionVars false

variable {n d : ℕ}

/-- A Jordan automorphism of `Herm n d`: a real-linear automorphism preserving the Jordan product
(stated for any `C` equal to `jprod A B`, so that no membership proof appears) and the trace. -/
def IsJordanAut (g : hermSub n d ≃ₗ[ℝ] hermSub n d) : Prop :=
  (∀ A B C : hermSub n d, (C : Mat n) = jprod (A : Mat n) B →
    (g C : Mat n) = jprod (g A : Mat n) (g B)) ∧
  ∀ A : hermSub n d, htr (g A : Mat n) = htr (A : Mat n)

namespace IsJordanAut

variable {g : hermSub n d ≃ₗ[ℝ] hermSub n d}

theorem symm (pkg : SpectralPackage n d) (hg : IsJordanAut g) : IsJordanAut g.symm := by
  refine ⟨fun A B C hC => ?_, fun A => by rw [← hg.2 (g.symm A), LinearEquiv.apply_symm_apply]⟩
  set A' := g.symm A; set B' := g.symm B
  let E : hermSub n d := ⟨jprod (A' : Mat n) B', pkg.jprod_mem _ A'.2 _ B'.2⟩
  have hE : g E = C := by
    apply Subtype.ext
    rw [hg.1 A' B' E rfl, hC]; simp [A', B']
  rw [← hE, LinearEquiv.symm_apply_apply]

theorem hinner_eq (pkg : SpectralPackage n d) (hg : IsJordanAut g) (A B : hermSub n d) :
    hinner (g A : Mat n) (g B) = hinner (A : Mat n) B := by
  let E : hermSub n d := ⟨jprod (A : Mat n) B, pkg.jprod_mem _ A.2 _ B.2⟩
  rw [tracePair (g A).2 (g B).2, ← hg.1 A B E rfl, hg.2, tracePair A.2 B.2]

theorem mem_idem_iff (pkg : SpectralPackage n d) (hg : IsJordanAut g) (A : hermSub n d) :
    (g A : Mat n) ∈ Idem n d ↔ (A : Mat n) ∈ Idem n d := by
  have key : ∀ {g : hermSub n d ≃ₗ[ℝ] hermSub n d}, IsJordanAut g → ∀ A : hermSub n d,
      (A : Mat n) ∈ Idem n d → (g A : Mat n) ∈ Idem n d := fun {g} hg A hA =>
    ⟨(g A).2, by rw [← hg.1 A A A hA.2.1.symm], by rw [hg.2]; exact hA.2.2⟩
  refine ⟨fun h => ?_, key hg A⟩
  have := key (hg.symm pkg) (g A) h
  rwa [LinearEquiv.symm_apply_apply] at this

theorem mem_posCone_iff (pkg : SpectralPackage n d) (hg : IsJordanAut g) (A : hermSub n d) :
    (g A : Mat n) ∈ PosCone n d ↔ (A : Mat n) ∈ PosCone n d := by
  have key : ∀ {g : hermSub n d ≃ₗ[ℝ] hermSub n d}, IsJordanAut g → ∀ A : hermSub n d,
      (A : Mat n) ∈ PosCone n d → (g A : Mat n) ∈ PosCone n d := fun {g} hg A hA => by
    refine pkg.mem_posCone_iff.2 ⟨(g A).2, fun P hP => ?_⟩
    let P' : hermSub n d := ⟨P, hP.1⟩
    have hP' : (g (g.symm P') : Mat n) = P := by simp [P']
    rw [← hP', hinner_eq pkg hg]
    refine pkg.pair_nonneg _ hA _ ((mem_idem_iff pkg hg _).1 (hP'.symm ▸ hP))
  refine ⟨fun h => ?_, key hg A⟩
  have := key (hg.symm pkg) (g A) h
  rwa [LinearEquiv.symm_apply_apply] at this

theorem mem_st_iff (pkg : SpectralPackage n d) (hg : IsJordanAut g) (A : hermSub n d) :
    (g A : Mat n) ∈ St n d ↔ (A : Mat n) ∈ St n d := by
  simp only [St, Set.mem_ofPred_eq, mem_posCone_iff pkg hg, hg.2]

end IsJordanAut

/-! ### Associative models -/

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [StarRing D]
  [ProjectiveFaces.Assoc.AssocScalar D] [FiniteDimensional ℝ D] [Nontrivial D] (f : MatEmb D d)

include f in
open ProjectiveFaces.Assoc in
/-- A frame of an associative model is `uᵢ uᵢ*` for an orthonormal family `u`. -/
theorem frame_vectors (hd : d = 1 ∨ d = 2 ∨ d = 4) {P : Fin n → Mat n} (hP : IsFrame n d P) :
    ∃ x : Fin n → Fin n → D, (∀ i j, star (x i) ⬝ᵥ x j = if i = j then 1 else 0) ∧
      ∀ i, P i = matMap f (vecMulVec (x i) (star (x i))) := by
  have hex : ∀ i, ∃ x : Fin n → D, star x ⬝ᵥ x = 1 ∧
      P i = matMap f (vecMulVec x (star x)) := fun i => by
    obtain ⟨P', hP'⟩ := exists_matMap f (hP.1 i).1.1
    obtain ⟨h1, h2, h3⟩ := (matMap_mem_idem_iff f P').1 (hP'.symm ▸ hP.1 i)
    obtain ⟨x, hx, rfl⟩ := (traceOne_idempotent_iff h1).1 ⟨h2, trace_eq_one_of_re h1 h3⟩
    exact ⟨x, hx, hP'.symm⟩
  choose x hx1 hx2 using hex
  refine ⟨x, fun i j => ?_, hx2⟩
  split_ifs with h
  · subst h; exact hx1 i
  · have h0 := hP.hinner_eq i j
    rw [ite_eq_right h, hx2, hx2,
      hinner_matMap f (isHermitian_vecMulVec _) (isHermitian_vecMulVec _),
      tracePair_vecMulVec_vecMulVec] at h0
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)

/-- The conjugation `S ↦ W S W*` by a unitary `W`, on Hermitian matrices over `D`. -/
def conjEquiv (W : Matrix (Fin n) (Fin n) D) (h1 : Wᴴ * W = 1) (h2 : W * Wᴴ = 1) :
    ProjectiveFaces.Assoc.hermSubmodule n D ≃ₗ[ℝ] ProjectiveFaces.Assoc.hermSubmodule n D where
  toFun S := ⟨W * S * Wᴴ, by
    change (W * (S : Matrix (Fin n) (Fin n) D) * Wᴴ)ᴴ = _
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, S.2.eq,
      Matrix.mul_assoc]⟩
  invFun S := ⟨Wᴴ * S * W, by
    change (Wᴴ * (S : Matrix (Fin n) (Fin n) D) * W)ᴴ = _
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, S.2.eq,
      Matrix.mul_assoc]⟩
  map_add' S T := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' r S := Subtype.ext (by simp [Matrix.mul_smul, Matrix.smul_mul])
  left_inv S := Subtype.ext (by
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
    rw [Matrix.mul_assoc, h1, Matrix.mul_one])
  right_inv S := Subtype.ext (by
    simp only [← Matrix.mul_assoc, h2, Matrix.one_mul]
    rw [Matrix.mul_assoc, h2, Matrix.mul_one])

theorem conj_rankOne (U : Matrix (Fin n) (Fin n) D) (i : Fin n) :
    U * diagonal (fun k => if k = i then (1 : D) else 0) * Uᴴ =
      vecMulVec (fun k => U k i) (star fun k => U k i) := by
  ext a b
  simp [Matrix.mul_apply, Matrix.diagonal_apply, vecMulVec_apply, conjTranspose_apply]

include f in
open ProjectiveFaces.Assoc in
/-- **Transitivity on frames**, associative models: two Jordan frames are related by a Jordan
automorphism. -/
theorem assoc_frame_trans (hd : d = 1 ∨ d = 2 ∨ d = 4) {P Q : Fin n → Mat n}
    (hP : IsFrame n d P) (hQ : IsFrame n d Q) :
    ∃ g : hermSub n d ≃ₗ[ℝ] hermSub n d, IsJordanAut g ∧
      ∀ i (A : hermSub n d), (A : Mat n) = P i → (g A : Mat n) = Q i := by
  obtain ⟨x, hx, hxP⟩ := frame_vectors f hd hP
  obtain ⟨y, hy, hyQ⟩ := frame_vectors f hd hQ
  set U : Matrix (Fin n) (Fin n) D := Matrix.of fun k i => x i k
  set V : Matrix (Fin n) (Fin n) D := Matrix.of fun k i => y i k
  have hU1 : Uᴴ * U = 1 := by
    ext i j; have := hx i j
    simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct, U, conjTranspose_apply] using this
  have hV1 : Vᴴ * V = 1 := by
    ext i j; have := hy i j
    simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct, V, conjTranspose_apply] using this
  have hU2 := mul_conjTranspose_self_eq_one hU1
  have hV2 := mul_conjTranspose_self_eq_one hV1
  set W := V * Uᴴ
  have hW1 : Wᴴ * W = 1 := by
    simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV1, Matrix.one_mul, hU2]
  have hW2 : W * Wᴴ = 1 := by
    simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul, hV2]
  have key : ∀ X Y : Matrix (Fin n) (Fin n) D, W * X * Wᴴ * (W * Y * Wᴴ) = W * (X * Y) * Wᴴ :=
    fun X Y => by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, hW1, Matrix.one_mul]
  refine ⟨(hermEquiv f).symm.trans ((conjEquiv W hW1 hW2).trans (hermEquiv f)), ⟨?_, ?_⟩, ?_⟩
  · intro A B C hC
    obtain ⟨A', rfl⟩ := (hermEquiv f).surjective A
    obtain ⟨B', rfl⟩ := (hermEquiv f).surjective B
    obtain ⟨C', rfl⟩ := (hermEquiv f).surjective C
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hermEquiv_apply] at hC ⊢
    rw [jprod_matMap] at hC
    have hC' := matMap_injective f hC
    rw [jprod_matMap]
    change matMap f (W * (C' : Matrix (Fin n) (Fin n) D) * Wᴴ) = matMap f ((1 / 2 : ℝ) •
      (W * (A' : Matrix (Fin n) (Fin n) D) * Wᴴ * (W * (B' : Matrix (Fin n) (Fin n) D) * Wᴴ) +
      W * (B' : Matrix (Fin n) (Fin n) D) * Wᴴ * (W * (A' : Matrix (Fin n) (Fin n) D) * Wᴴ)))
    rw [key, key, hC', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  · intro A
    obtain ⟨A', rfl⟩ := (hermEquiv f).surjective A
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hermEquiv_apply]
    change htr (matMap f (W * (A' : Matrix (Fin n) (Fin n) D) * Wᴴ)) = _
    rw [htr_matMap, htr_matMap, re_trace_mul_comm, ← Matrix.mul_assoc, hW1, Matrix.one_mul]
  · intro i A hA
    obtain ⟨A', rfl⟩ := (hermEquiv f).surjective A
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hermEquiv_apply] at hA ⊢
    change matMap f (W * (A' : Matrix (Fin n) (Fin n) D) * Wᴴ) = Q i
    have hA' : (A' : Matrix (Fin n) (Fin n) D) =
        U * diagonal (fun k => if k = i then (1 : D) else 0) * Uᴴ := by
      apply matMap_injective f; rw [hA, hxP, conj_rankOne]; rfl
    have hV : vecMulVec (y i) (star (y i)) =
        V * diagonal (fun k => if k = i then (1 : D) else 0) * Vᴴ := by rw [conj_rankOne]; rfl
    rw [hA', hyQ, hV]
    congr 1
    simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hU1,
      Matrix.one_mul]

end ProjectiveFaces.Spectral
