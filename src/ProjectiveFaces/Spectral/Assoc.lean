module

public import ProjectiveFaces.Spectral.Basic
public import ProjectiveFaces.Herm.Matrix

/-!
# The spectral package for the associative models

For `D = ℝ, ℂ, ℍ` and an embedding `f : MatEmb D d` of `D` onto `coef d`, the spectral theorem for
Hermitian matrices over `D` (`ProjectiveFaces.Assoc.assocSpectral`, a unitary diagonalization)
transfers through the entrywise map `matMap f` to the shared carrier: the columns `uᵢ` of the
unitary give the frame `uᵢ uᵢ*`. Positivity, the pairing with idempotents and the orthogonality
of idempotents with zero pairing are read from the matrix model (`Assoc.posCone_selfDual`,
`Assoc.traceOne_idempotent_iff`).

Reference: the paper's Lemma 2.7(i), associative cases; R. A. Horn and C. R. Johnson,
*Matrix analysis*, Theorem 2.5.6 (spectral theorem), and F. Zhang, *Quaternions and matrices of
quaternions*, Linear Algebra Appl. 251 (1997), Corollary 6.2 (quaternionic case).
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Spectral

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm Matrix

set_option linter.unusedSectionVars false

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [StarRing D]
  [ProjectiveFaces.Assoc.AssocScalar D] {n d : ℕ}

/-! ### Rank-one matrices over `D` -/

theorem vecMulVec_mul_vecMulVec (x y : Fin n → D) :
    vecMulVec x (star x) * vecMulVec y (star y) =
      Matrix.of fun a b => x a * (star x ⬝ᵥ y) * star (y b) := by
  ext a b
  simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, of_apply, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by simp only [mul_assoc]

theorem star_dotProduct_star (x y : Fin n → D) : star (star x ⬝ᵥ y) = star y ⬝ᵥ x := by
  simp only [dotProduct, star_sum, star_mul, star_star, Pi.star_apply]

theorem vecMulVec_mulVec (x y : Fin n → D) :
    vecMulVec y (star y) *ᵥ x = fun a => y a * (star y ⬝ᵥ x) := by
  funext a
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, Finset.mul_sum, mul_assoc]

/-- Unit columns with zero pairing give rank-one matrices with zero product. -/
theorem tracePair_vecMulVec_vecMulVec (x y : Fin n → D) :
    ProjectiveFaces.Assoc.tracePair (vecMulVec x (star x)) (vecMulVec y (star y)) =
      ‖star x ⬝ᵥ y‖ ^ 2 := by
  rw [ProjectiveFaces.Assoc.tracePair_vecMulVec, vecMulVec_mulVec]
  have : star x ⬝ᵥ (fun a => y a * (star y ⬝ᵥ x)) = (star x ⬝ᵥ y) * star (star x ⬝ᵥ y) := by
    rw [star_dotProduct_star]
    simp only [dotProduct, Finset.sum_mul, mul_assoc]
  rw [this, ProjectiveFaces.Assoc.re_mul_star_self]

/-- For orthonormal columns `u`, the rank-one matrices `uᵢ uᵢ*` are orthogonal idempotents. -/
theorem vecMulVec_mul_of_orthonormal {m : Type*} [DecidableEq m] {u : m → Fin n → D}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0) (i j : m) :
    vecMulVec (u i) (star (u i)) * vecMulVec (u j) (star (u j)) =
      if i = j then vecMulVec (u i) (star (u i)) else 0 := by
  rw [vecMulVec_mul_vecMulVec, hu]
  split_ifs with h
  · subst h; ext a b; simp [vecMulVec_apply]
  · ext a b; simp

/-! ### The embedding -/

variable (f : MatEmb D d)

theorem toLin_one (hd : d = 1 ∨ d = 2 ∨ d = 4) : f.toLin 1 = cone := by
  have hc : cone ∈ coef d := by
    have := smul_cone_mem_coef (d := d) (by omega) 1; rwa [one_smul] at this
  obtain ⟨y, hy⟩ := f.exists_eq hc
  have := f.map_mul 1 y
  rw [one_mul, hy, cmul_one_right] at this
  exact this.symm

theorem matMap_one (hd : d = 1 ∨ d = 2 ∨ d = 4) : matMap (n := n) f 1 = hone n := by
  funext i j
  simp only [matMap_apply, Matrix.one_apply, hone]
  split_ifs
  · exact toLin_one f hd
  · exact map_zero _

theorem trace_eq_one_of_re {P : Matrix (Fin n) (Fin n) D} (hP : P.IsHermitian)
    (h : ProjectiveFaces.Assoc.re (trace P) = 1) : trace P = 1 := by
  have hs : star (trace P) = trace P := by rw [← trace_conjTranspose, hP.eq]
  rw [ProjectiveFaces.Assoc.eq_algebraMap_re_of_star_eq hs, h, map_one]

theorem posCone_add {A B : Matrix (Fin n) (Fin n) D} (hA : A ∈ ProjectiveFaces.Assoc.posCone n D)
    (hB : B ∈ ProjectiveFaces.Assoc.posCone n D) : A + B ∈ ProjectiveFaces.Assoc.posCone n D :=
  ⟨hA.1.add hB.1, fun x => by
    rw [add_mulVec, dotProduct_add, map_add]; exact add_nonneg (hA.2 x) (hB.2 x)⟩

theorem posCone_smul {t : ℝ} (ht : 0 ≤ t) {A : Matrix (Fin n) (Fin n) D}
    (hA : A ∈ ProjectiveFaces.Assoc.posCone n D) : t • A ∈ ProjectiveFaces.Assoc.posCone n D :=
  ⟨by
    have : (t • A)ᴴ = t • Aᴴ := by
      ext a b; simp [conjTranspose_apply, ProjectiveFaces.Assoc.star_smul']
    rw [IsHermitian, this, hA.1.eq], fun x => by
    rw [smul_mulVec, dotProduct_smul, map_smul, smul_eq_mul]; exact mul_nonneg ht (hA.2 x)⟩

theorem idem_posCone {P : Matrix (Fin n) (Fin n) D} (hP : P.IsHermitian) (hPP : P * P = P) :
    P ∈ ProjectiveFaces.Assoc.posCone n D :=
  ⟨hP, fun x => by
    have : P = Pᴴ * P := by rw [hP.eq, hPP]
    rw [this, ProjectiveFaces.Assoc.re_dotProduct_conjTranspose_mul_self]
    exact ProjectiveFaces.Assoc.sqNorm_nonneg _⟩

/-! ### The package -/

variable [FiniteDimensional ℝ D] [Nontrivial D]

include f in
open ProjectiveFaces.Assoc in
/-- Spectral decomposition in an associative model. -/
theorem assoc_spectral (hd : d = 1 ∨ d = 2 ∨ d = 4) {A : Mat n} (hA : A ∈ Herm n d) :
    ∃ (t : Fin n → ℝ) (P : Fin n → Mat n), IsFrame n d P ∧ A = ∑ i, t i • P i := by
  obtain ⟨A', rfl⟩ := exists_matMap f hA.1
  have hH : A'.IsHermitian := (matMap_mem_herm_iff f A').1 hA
  obtain ⟨U, t, hU1, hU2, hAU⟩ := assocSpectral hH
  set u : Fin n → Fin n → D := fun i k => U k i with hu_def
  have hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0 := fun i j => by
    have := congrFun (congrFun hU1 i) j
    simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct, u, conjTranspose_apply] using this
  have hsum : ∑ i, vecMulVec (u i) (star (u i)) = 1 := by
    rw [← hU2]; ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply, vecMulVec_apply, u, conjTranspose_apply]
  have hdec : A' = ∑ i, t i • vecMulVec (u i) (star (u i)) := by
    rw [hAU]; ext a b
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
      vecMulVec_apply, conjTranspose_apply, Pi.star_apply, u]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, ← mul_assoc, Algebra.commutes]
    simp [Matrix.diagonal_apply]
  have htr : ∀ i, re (trace (vecMulVec (u i) (star (u i)))) = 1 := fun i => by
    have : re (trace (vecMulVec (u i) (star (u i)))) = re (star (u i) ⬝ᵥ u i) := by
      simp only [trace, diag, vecMulVec_apply, dotProduct, Pi.star_apply, map_sum]
      exact Finset.sum_congr rfl fun a _ => re_mul_comm _ _
    rw [this, hu, ite_eq_left rfl, ← map_one (algebraMap ℝ D), re_algebraMap]
  refine ⟨t, fun i => matMap f (vecMulVec (u i) (star (u i))), ⟨fun i => ?_, fun i j hij => ?_, ?_⟩, ?_⟩
  · exact (matMap_mem_idem_iff f _).2 ⟨isHermitian_vecMulVec _,
      by rw [vecMulVec_mul_of_orthonormal hu, ite_eq_left rfl], htr i⟩
  · rw [jprod_matMap, vecMulVec_mul_of_orthonormal hu, vecMulVec_mul_of_orthonormal hu,
      ite_eq_right hij, ite_eq_right (Ne.symm hij)]
    simp
  · rw [← map_sum, hsum, matMap_one f hd]
  · conv_lhs => rw [hdec]
    rw [map_sum]; simp only [map_smul]

include f in
open ProjectiveFaces.Assoc in
/-- The spectral package of an associative model `D = ℝ, ℂ, ℍ`, `d = 1, 2, 4`. -/
theorem assocPackage (hd : d = 1 ∨ d = 2 ∨ d = 4) : SpectralPackage n d := by
  have hd8 : d ≠ 8 := by omega
  have hdd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 := by omega
  refine ⟨fun A hA B hB => jprod_mem hdd hA hB, fun A hA => assoc_spectral f hd hA, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · have := (matMap_mem_posCone_iff (n := n) f hd8 0).2 ⟨isHermitian_zero, fun x => by simp⟩
    simpa using this
  · intro A hA B hB
    obtain ⟨A', rfl⟩ := exists_matMap f hA.1.1
    obtain ⟨B', rfl⟩ := exists_matMap f hB.1.1
    rw [← map_add]
    exact (matMap_mem_posCone_iff f hd8 _).2 (posCone_add ((matMap_mem_posCone_iff f hd8 _).1 hA)
      ((matMap_mem_posCone_iff f hd8 _).1 hB))
  · intro t ht A hA
    obtain ⟨A', rfl⟩ := exists_matMap f hA.1.1
    rw [← map_smul]
    exact (matMap_mem_posCone_iff f hd8 _).2 (posCone_smul ht ((matMap_mem_posCone_iff f hd8 _).1 hA))
  · intro P hP
    obtain ⟨P', rfl⟩ := exists_matMap f hP.1.1
    obtain ⟨h1, h2, -⟩ := (matMap_mem_idem_iff f P').1 hP
    exact (matMap_mem_posCone_iff f hd8 _).2 (idem_posCone h1 h2)
  · intro A hA P hP
    obtain ⟨A', rfl⟩ := exists_matMap f hA.1.1
    obtain ⟨P', rfl⟩ := exists_matMap f hP.1.1
    have hA' := (matMap_mem_posCone_iff f hd8 _).1 hA
    obtain ⟨h1, h2, -⟩ := (matMap_mem_idem_iff f P').1 hP
    rw [hinner_matMap f hA'.1 h1]
    exact (posCone_selfDual hA'.1).1 hA' P' (idem_posCone h1 h2)
  · intro P hP Q hQ h0
    obtain ⟨P', rfl⟩ := exists_matMap f hP.1.1
    obtain ⟨Q', rfl⟩ := exists_matMap f hQ.1.1
    obtain ⟨hP1, hP2, hP3⟩ := (matMap_mem_idem_iff f P').1 hP
    obtain ⟨hQ1, hQ2, hQ3⟩ := (matMap_mem_idem_iff f Q').1 hQ
    obtain ⟨x, -, rfl⟩ := (traceOne_idempotent_iff hP1).1 ⟨hP2, trace_eq_one_of_re hP1 hP3⟩
    obtain ⟨y, -, rfl⟩ := (traceOne_idempotent_iff hQ1).1 ⟨hQ2, trace_eq_one_of_re hQ1 hQ3⟩
    rw [hinner_matMap f hP1 hQ1, tracePair_vecMulVec_vecMulVec] at h0
    have hv : star x ⬝ᵥ y = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
    have hv' : star y ⬝ᵥ x = 0 := by rw [← star_dotProduct_star, hv, star_zero]
    rw [jprod_matMap, vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, hv, hv']
    have : (Matrix.of fun a b => x a * (0 : D) * star (y b)) +
        Matrix.of (fun a b => y a * (0 : D) * star (x b)) = 0 := by ext a b; simp
    rw [this, smul_zero, map_zero]

end ProjectiveFaces.Spectral
