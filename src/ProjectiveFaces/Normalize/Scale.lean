module

public import ProjectiveFaces.Spectral
public import CompanionProjectiveRayMaps

/-!
# Positive diagonal scaling preserves the positive cone

For real `s : Fin n → ℝ`, `scaleMat s S` has entries `sₐ s_b S_ab`; for the associative models
this is the congruence `S ↦ D S D` with `D = diag(s)`. For `s` positive it maps the positive cone
of every allowed model into itself, and `scaleMat s⁻¹` inverts it.

Associative models: a congruence by the real diagonal `D` preserves positive semidefiniteness.
Octonionic model: `scaleMat s` is `s₀²` times the rescaling `diagScale (s₁/s₀) (s₂/s₀)` of
the package albert-sequential-measurements (the author's published package, v3.0.1, commit
`4bdf217`, files `src/CompanionProjectiveMetricInvariant.lean`, `src/CompanionProjectiveRayMaps.lean`),
which maps positive rays of trace-one idempotents to positive rays of trace-one idempotents
(`positiveDiagonalCongruence`); since these rays generate the cone, so does `scaleMat s`.

Reference: the paper's Proposition 4.8, proof (the scaling `S ↦ D S D` preserves the cone, also
over the octonions).
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Normalize

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Spectral
open Matrix

set_option linter.unusedSectionVars false

variable {n d : ℕ}

/-- Entrywise scaling `S_ab ↦ s_a s_b S_ab`, that is `S ↦ diag(s) S diag(s)`. -/
def scaleMat (s : Fin n → ℝ) : Mat n →ₗ[ℝ] Mat n where
  toFun S := fun a b => (s a * s b) • S a b
  map_add' S T := by funext a b; exact smul_add _ _ _
  map_smul' r S := by funext a b; simp only [Matrix.smul_apply, RingHom.id_apply]; exact smul_comm _ _ _

@[simp] theorem scaleMat_apply (s : Fin n → ℝ) (S : Mat n) (a b : Fin n) :
    scaleMat s S a b = (s a * s b) • S a b := rfl

theorem scaleMat_mem_herm (s : Fin n → ℝ) {S : Mat n} (hS : S ∈ Herm n d) :
    scaleMat s S ∈ Herm n d :=
  ⟨fun a b => (coefSub d).smul_mem _ (hS.1 a b), fun a b => by
    simp only [scaleMat_apply, hS.2 a b, cconj_smul, mul_comm]⟩

theorem scaleMat_inv (s : Fin n → ℝ) (hs : ∀ i, s i ≠ 0) (S : Mat n) :
    scaleMat (fun i => (s i)⁻¹) (scaleMat s S) = S := by
  funext a b
  simp only [scaleMat_apply, smul_smul]
  rw [show (s a)⁻¹ * (s b)⁻¹ * (s a * s b) = 1 by field_simp [hs a, hs b], one_smul]

theorem htr_scaleMat (s : Fin n → ℝ) (S : Mat n) :
    htr (scaleMat s S) = ∑ i, s i ^ 2 * (S i i).1.re := by
  simp [htr, sq]

/-! ### Associative models -/

section Assoc

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [StarRing D]
  [ProjectiveFaces.Assoc.AssocScalar D] (f : MatEmb D d)

theorem matMap_diag_congr (s : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) D) :
    matMap f (diagonal (fun i => algebraMap ℝ D (s i)) * S * diagonal (fun i => algebraMap ℝ D (s i)))
      = scaleMat s (matMap f S) := by
  funext a b
  simp only [matMap_apply, scaleMat_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [← map_smul, ← Algebra.smul_def, smul_mul_assoc, ← Algebra.commutes, ← Algebra.smul_def,
    smul_smul]

theorem diag_congr_posCone (s : Fin n → ℝ) {S : Matrix (Fin n) (Fin n) D}
    (hS : S ∈ ProjectiveFaces.Assoc.posCone n D) :
    diagonal (fun i => algebraMap ℝ D (s i)) * S * diagonal (fun i => algebraMap ℝ D (s i)) ∈
      ProjectiveFaces.Assoc.posCone n D := by
  set M := diagonal (fun i => algebraMap ℝ D (s i))
  have hM : Mᴴ = M := by
    simp [M, diagonal_conjTranspose, ProjectiveFaces.Assoc.star_algebraMap']
  refine ⟨?_, fun x => ?_⟩
  · change (M * S * M)ᴴ = M * S * M
    rw [conjTranspose_mul, conjTranspose_mul, hM, hS.1.eq, Matrix.mul_assoc]
  · have := ProjectiveFaces.Assoc.star_mulVec_dotProduct_congr S M x
    rw [hM] at this
    rw [← this]; exact hS.2 _

theorem assoc_scale_mem (f : MatEmb D d) (hd8 : d ≠ 8) (s : Fin n → ℝ) {S : Mat n}
    (hS : S ∈ PosCone n d) : scaleMat s S ∈ PosCone n d := by
  obtain ⟨S', rfl⟩ := exists_matMap f hS.1.1
  rw [← matMap_diag_congr]
  exact (matMap_mem_posCone_iff f hd8 _).2
    (diag_congr_posCone s ((matMap_mem_posCone_iff f hd8 _).1 hS))

end Assoc

/-! ### The octonionic model -/

section Oct

open AlbertSequential AlbertSequential.ProjectiveMetricInvariant ProjectiveFaces.Albert

theorem toAlb_fst (A : Mat 3) (i : Fin 3) : (toAlb A).1 i = (A i i).1.re := rfl
theorem toAlb_snd0 (A : Mat 3) : (toAlb A).2 0 = A 0 1 := rfl
theorem toAlb_snd1 (A : Mat 3) : (toAlb A).2 1 = A 0 2 := rfl
theorem toAlb_snd2 (A : Mat 3) : (toAlb A).2 2 = A 1 2 := rfl

theorem toAlb_scaleMat (s : Fin 3 → ℝ) (hs0 : s 0 ≠ 0) (S : Mat 3) :
    toAlb (scaleMat s S) = (s 0 ^ 2) • diagScale (s 1 / s 0) (s 2 / s 0) (toAlb S) := by
  apply Prod.ext
  · funext i; fin_cases i
    · change ((s 0 * s 0) • S 0 0).1.re = s 0 ^ 2 * (S 0 0).1.re
      rw [Prod.smul_fst, Quaternion.re_smul, smul_eq_mul, sq]
    · change ((s 1 * s 1) • S 1 1).1.re = s 0 ^ 2 * ((s 1 / s 0) ^ 2 * (S 1 1).1.re)
      simp; field_simp
    · change ((s 2 * s 2) • S 2 2).1.re = s 0 ^ 2 * ((s 2 / s 0) ^ 2 * (S 2 2).1.re)
      simp; field_simp
  · funext k; fin_cases k
    · change (s 0 * s 1) • S 0 1 = s 0 ^ 2 • ((s 1 / s 0) • S 0 1)
      rw [smul_smul]; congr 1; field_simp
    · change (s 0 * s 2) • S 0 2 = s 0 ^ 2 • ((s 2 / s 0) • S 0 2)
      rw [smul_smul]; congr 1; field_simp
    · change (s 1 * s 2) • S 1 2 = s 0 ^ 2 • ((s 1 / s 0 * (s 2 / s 0)) • S 1 2)
      rw [smul_smul]; congr 1; field_simp

theorem isAtom_toAlb {P : Mat 3} (hP : P ∈ Idem 3 8) : IsAtom (toAlb P) :=
  ⟨toMat_injective' (by rw [toMat_jordanMul, toMat_toAlb hP.1]; exact hP.2.1),
    by rw [← htr_toMat, toMat_toAlb hP.1]; exact hP.2.2⟩

theorem toMat_idem {q : Alb} (hq : IsAtom q) : toMat q ∈ Idem 3 8 :=
  ⟨toMat_mem q, by rw [← toMat_jordanMul, hq.1], by rw [htr_toMat, hq.2]⟩

theorem oct_scale_idem (s : Fin 3 → ℝ) (hs : ∀ i, 0 < s i) {P : Mat 3} (hP : P ∈ Idem 3 8) :
    scaleMat s P ∈ PosCone 3 8 := by
  have pkg := octPackage'
  have hray : IsPositiveAtomRay (toAlb P) :=
    ⟨1, ⟨toAlb P, isAtom_toAlb hP⟩, one_pos, (one_smul _ _).symm⟩
  obtain ⟨r, q, hr, hq⟩ := ((positiveDiagonalCongruence (s 1 / s 0) (s 2 / s 0)
    (div_pos (hs 1) (hs 0)) (div_pos (hs 2) (hs 0))).map_ray (toAlb P)).2 hray
  change diagScale (s 1 / s 0) (s 2 / s 0) (toAlb P) = r • q.val at hq
  have : scaleMat s P = (s 0 ^ 2 * r) • toMat q.val := by
    rw [← toMat_toAlb (scaleMat_mem_herm s hP.1), toAlb_scaleMat s (hs 0).ne', hq, smul_smul,
      map_smul]
  rw [this]
  exact pkg.smul_mem _ (by have := hs 0; positivity) _ (pkg.idem_mem (toMat_idem q.2))

end Oct

/-- **Positive diagonal scaling preserves the cone**, every allowed model. -/
theorem scale_mem_posCone (h : Allowed n d) (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) {S : Mat n}
    (hS : S ∈ PosCone n d) : scaleMat s S ∈ PosCone n d := by
  rcases h with ⟨-, h | h | h⟩ | ⟨rfl, rfl⟩
  · subst h; exact assoc_scale_mem matReal (by omega) s hS
  · subst h; exact assoc_scale_mem matComplex (by omega) s hS
  · subst h; exact assoc_scale_mem matQuat (by omega) s hS
  · have pkg := octPackage'
    obtain ⟨t, P, hP, rfl, ht⟩ := pkg.spectral_pos hS
    rw [map_sum]
    exact Finset.sum_induction _ (· ∈ PosCone 3 8) (fun a b ha hb => pkg.add_mem a ha b hb)
      pkg.zero_mem fun i _ => by
        rw [map_smul]; exact pkg.smul_mem _ (ht i) _ (oct_scale_idem s hs (hP.1 i))

theorem scale_mem_posCone_iff (h : Allowed n d) (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) (S : Mat n) :
    scaleMat s S ∈ PosCone n d ↔ S ∈ PosCone n d := by
  refine ⟨fun hS => ?_, scale_mem_posCone h s hs⟩
  rw [← scaleMat_inv s (fun i => (hs i).ne') S]
  exact scale_mem_posCone h _ (fun i => inv_pos.2 (hs i)) hS

end ProjectiveFaces.Normalize
