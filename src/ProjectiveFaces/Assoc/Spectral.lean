/-
The spectral theorem for Hermitian matrices of arbitrary order over `ℝ`, `ℂ` and `ℍ[ℝ]`.

The proof is uniform in the scalars of `AssocScalar`.  A unit maximizer of the real quadratic
form `x ↦ Re (x* (A x))` on the unit sphere of an `A`-invariant real subspace is an
eigenvector with a real eigenvalue (the maximum minus the form is a positive semidefinite real
quadratic form vanishing at the maximizer, so the maximizer lies in its radical).  Repeating
this on the vectors Hermitian-orthogonal to the eigenvectors already found, a real dimension
count produces `n` orthonormal eigenvectors.  This is the classical variational proof; see
for instance F. Zhang, *Quaternions and matrices of quaternions*, Linear Algebra Appl. 251
(1997), Theorem 5.3.6(c), and R. A. Horn and C. R. Johnson, *Matrix Analysis*, Theorem 4.1.5
for the complex case.
-/
module

public import ProjectiveFaces.Assoc.Scalar
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace ProjectiveFaces.Assoc

open Matrix

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [StarRing D] [AssocScalar D]
variable {n : ℕ}

/-- The squared length `∑ ‖x i‖²` of a column. -/
noncomputable def sqNorm (x : Fin n → D) : ℝ := ∑ i, ‖x i‖ ^ 2

theorem star_dotProduct_self (x : Fin n → D) :
    star x ⬝ᵥ x = algebraMap ℝ D (sqNorm x) := by
  simp only [dotProduct, Pi.star_apply, star_mul_self', sqNorm, map_sum]

theorem re_star_dotProduct_self (x : Fin n → D) : re (star x ⬝ᵥ x) = sqNorm x := by
  rw [star_dotProduct_self, re_algebraMap]

omit [NormedAlgebra ℝ D] [StarRing D] [AssocScalar D] in
theorem sqNorm_nonneg (x : Fin n → D) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [NormedAlgebra ℝ D] [StarRing D] [AssocScalar D] in
theorem sqNorm_eq_zero_iff {x : Fin n → D} : sqNorm x = 0 ↔ x = 0 := by
  rw [sqNorm, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  simp [funext_iff]

omit [StarRing D] [AssocScalar D] in
theorem sqNorm_smul (c : ℝ) (x : Fin n → D) : sqNorm (c • x) = c ^ 2 * sqNorm x := by
  simp only [sqNorm, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Finset.mul_sum]

theorem star_smul_vec (r : ℝ) (x : Fin n → D) : star (r • x) = r • star x := by
  funext i; exact star_smul' r (x i)

theorem re_star_dotProduct_comm (x y : Fin n → D) :
    re (star x ⬝ᵥ y) = re (star y ⬝ᵥ x) := by
  rw [Matrix.star_dotProduct x y, re_star]

omit [NormedAlgebra ℝ D] [AssocScalar D] in
/-- For Hermitian `A`, `(A x)* y = x* (A y)`. -/
theorem star_mulVec_dotProduct {A : Matrix (Fin n) (Fin n) D} (hA : A.IsHermitian)
    (x y : Fin n → D) : star (A *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (A *ᵥ y) := by
  rw [Matrix.star_mulVec, hA.eq, Matrix.dotProduct_mulVec]

/-- The real quadratic form `x ↦ Re (x* (A x))`. -/
noncomputable def hermForm (A : Matrix (Fin n) (Fin n) D) (x : Fin n → D) : ℝ :=
  re (star x ⬝ᵥ (A *ᵥ x))

theorem hermForm_smul (A : Matrix (Fin n) (Fin n) D) (c : ℝ) (x : Fin n → D) :
    hermForm A (c • x) = c ^ 2 * hermForm A x := by
  simp only [hermForm, star_smul_vec, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    map_smul, smul_eq_mul]
  ring

private theorem eq_zero_of_forall_nonneg {B c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s : ℝ, 0 ≤ 2 * s * B + s ^ 2 * c) : B = 0 := by
  have hpos : 0 < (c + 1) ^ 2 := by positivity
  have key : 2 * (-B / (c + 1)) * B + (-B / (c + 1)) ^ 2 * c
      = -(B ^ 2 * (c + 2)) / (c + 1) ^ 2 := by
    field_simp
    ring
  have h1 := h (-B / (c + 1))
  rw [key, le_div_iff₀ hpos, zero_mul] at h1
  have h2 : B ^ 2 = 0 := by nlinarith [sq_nonneg B]
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2

/-- A Hermitian matrix has a unit eigenvector with real eigenvalue in every nonzero invariant
real subspace. -/
theorem exists_eigen_in_submodule [FiniteDimensional ℝ D] {A : Matrix (Fin n) (Fin n) D}
    (hA : A.IsHermitian) (W : Submodule ℝ (Fin n → D)) (hW : ∀ x ∈ W, A *ᵥ x ∈ W)
    (hne : W ≠ ⊥) : ∃ v ∈ W, sqNorm v = 1 ∧ ∃ s : ℝ, A *ᵥ v = s • v := by
  have := FiniteDimensional.proper_real D
  set S : Set (Fin n → D) := {x | x ∈ W ∧ sqNorm x = 1} with hS
  have hcont_sq : Continuous (sqNorm : (Fin n → D) → ℝ) := by
    unfold sqNorm; fun_prop
  have hclosed : IsClosed S :=
    (Submodule.isClosed_of_finiteDimensional W).inter (isClosed_eq hcont_sq continuous_const)
  have hbdd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin n → D)) (r := 1)).subset ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 : ‖x i‖ ^ 2 ≤ sqNorm x :=
      Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    rw [hx.2] at h1
    nlinarith [norm_nonneg (x i)]
  have hcpt : IsCompact S := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  -- normalizing a nonzero vector
  have hnorm : ∀ y : Fin n → D, y ≠ 0 →
      sqNorm ((Real.sqrt (sqNorm y))⁻¹ • y) = 1 := by
    intro y hy
    have hN : 0 < sqNorm y :=
      lt_of_le_of_ne (sqNorm_nonneg y) (Ne.symm (mt sqNorm_eq_zero_iff.mp hy))
    rw [sqNorm_smul, inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']
  have hSne : S.Nonempty := by
    obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).mp hne
    exact ⟨_, W.smul_mem _ hwW, hnorm w hw0⟩
  have hstar : Continuous (fun x : Fin n → D => star x) :=
    continuous_pi fun i =>
      (LinearMap.continuous_of_finiteDimensional (starLin : D →ₗ[ℝ] D)).comp (continuous_apply i)
  have hf : Continuous (hermForm A) :=
    (LinearMap.continuous_of_finiteDimensional (re : D →ₗ[ℝ] ℝ)).comp
      (hstar.dotProduct (continuous_const.matrix_mulVec continuous_id))
  obtain ⟨u, ⟨huW, hu1⟩, hmax⟩ := hcpt.exists_isMaxOn hSne hf.continuousOn
  set t := hermForm A u with ht
  -- the form is bounded by `t` times the squared length on `W`
  have hle : ∀ y ∈ W, hermForm A y ≤ t * sqNorm y := by
    intro y hyW
    by_cases hy : y = 0
    · subst hy; simp [hermForm, sqNorm]
    have hN : 0 < sqNorm y :=
      lt_of_le_of_ne (sqNorm_nonneg y) (Ne.symm (mt sqNorm_eq_zero_iff.mp hy))
    have hz := hmax ⟨W.smul_mem ((Real.sqrt (sqNorm y))⁻¹) hyW, hnorm y hy⟩
    simp only [Set.mem_ofPred_eq] at hz
    rw [hermForm_smul, inv_pow, Real.sq_sqrt hN.le] at hz
    have := (inv_mul_le_iff₀ hN).mp hz
    linarith
  -- the polarized form vanishes against `W`
  have hrad : ∀ y ∈ W,
      t * re (star u ⬝ᵥ y) - re (star u ⬝ᵥ (A *ᵥ y)) = 0 := by
    intro y hyW
    have hsym : re (star y ⬝ᵥ (A *ᵥ u)) = re (star u ⬝ᵥ (A *ᵥ y)) := by
      rw [re_star_dotProduct_comm, star_mulVec_dotProduct hA]
    have hyy := hle y hyW
    refine eq_zero_of_forall_nonneg (c := t * sqNorm y - hermForm A y) (by linarith) ?_
    intro s
    have h := hle (u + s • y) (W.add_mem huW (W.smul_mem s hyW))
    have hexp : hermForm A (u + s • y) = t + s * re (star u ⬝ᵥ (A *ᵥ y))
        + s * re (star y ⬝ᵥ (A *ᵥ u)) + s ^ 2 * hermForm A y := by
      simp only [hermForm, star_add, star_smul_vec, Matrix.mulVec_add, Matrix.mulVec_smul,
        add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, map_add, map_smul,
        smul_eq_mul, ht]
      ring
    have hexp2 : sqNorm (u + s • y) = 1 + 2 * s * re (star u ⬝ᵥ y) + s ^ 2 * sqNorm y := by
      rw [← re_star_dotProduct_self, ← re_star_dotProduct_self, ← hu1,
        ← re_star_dotProduct_self u]
      simp only [star_add, star_smul_vec, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, map_add, map_smul, smul_eq_mul]
      rw [re_star_dotProduct_comm y u]
      ring
    rw [hexp, hexp2, hsym] at h
    nlinarith
  -- conclude with `y = t u - A u`
  refine ⟨u, huW, hu1, t, ?_⟩
  set y := t • u - A *ᵥ u with hy
  have hyW : y ∈ W := W.sub_mem (W.smul_mem t huW) (hW u huW)
  have h0 := hrad y hyW
  have hsym : re (star u ⬝ᵥ (A *ᵥ y)) = re (star (A *ᵥ u) ⬝ᵥ y) := by
    rw [star_mulVec_dotProduct hA]
  have hyy : re (star y ⬝ᵥ y) = t * re (star u ⬝ᵥ y) - re (star (A *ᵥ u) ⬝ᵥ y) := by
    rw [hy]
    simp only [star_sub, star_smul_vec, sub_dotProduct, smul_dotProduct, map_sub, map_smul,
      smul_eq_mul]
  rw [hsym, ← hyy, re_star_dotProduct_self, sqNorm_eq_zero_iff, hy, sub_eq_zero] at h0
  exact h0.symm


/-- `n` orthonormal eigenvectors, built one at a time.  For `k ≤ n` there are `k` columns,
pairwise Hermitian-orthonormal, each an eigenvector of `A` with a real eigenvalue. -/
theorem exists_orthonormal_eigenvectors [FiniteDimensional ℝ D] [Nontrivial D]
    {A : Matrix (Fin n) (Fin n) D} (hA : A.IsHermitian) :
    ∀ k, k ≤ n → ∃ (u : Fin k → Fin n → D) (t : Fin k → ℝ),
      (∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0) ∧ ∀ i, A *ᵥ u i = t i • u i
  | 0, _ => ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | k + 1, hk => by
    obtain ⟨u, t, horth, heig⟩ := exists_orthonormal_eigenvectors hA k (by omega)
    let L : (Fin n → D) →ₗ[ℝ] (Fin k → D) :=
      { toFun := fun x i => star (u i) ⬝ᵥ x
        map_add' := fun x y => by funext i; simp [dotProduct_add]
        map_smul' := fun r x => by funext i; simp [dotProduct_smul] }
    have hL : ∀ x, x ∈ LinearMap.ker L ↔ ∀ i, star (u i) ⬝ᵥ x = 0 := by
      intro x
      simp only [LinearMap.mem_ker, L, LinearMap.coe_mk, AddHom.coe_mk, funext_iff,
        Pi.zero_apply]
    have hinv : ∀ x ∈ LinearMap.ker L, A *ᵥ x ∈ LinearMap.ker L := by
      intro x hx
      rw [hL] at hx ⊢
      intro i
      rw [← star_mulVec_dotProduct hA, heig i, star_smul_vec, smul_dotProduct, hx i, smul_zero]
    have hne : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      rw [hbot, finrank_bot, add_zero] at hrn
      have hle := Submodule.finrank_le (LinearMap.range L)
      have e1 : Module.finrank ℝ (Fin n → D) = n * Module.finrank ℝ D := by
        rw [Module.finrank_pi_fintype]; simp
      have e2 : Module.finrank ℝ (Fin k → D) = k * Module.finrank ℝ D := by
        rw [Module.finrank_pi_fintype]; simp
      rw [e1] at hrn
      rw [e2] at hle
      have hd : 0 < Module.finrank ℝ D := Module.finrank_pos
      have : (k + 1) * Module.finrank ℝ D ≤ n * Module.finrank ℝ D :=
        Nat.mul_le_mul_right _ hk
      nlinarith
    obtain ⟨v, hvW, hv1, s, hvs⟩ := exists_eigen_in_submodule hA _ hinv hne
    rw [hL] at hvW
    refine ⟨Fin.snoc u v, Fin.snoc t s, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [Fin.snoc_last, star_dotProduct_self, hv1]
      · rw [Fin.snoc_last, Fin.snoc_castSucc, Matrix.star_dotProduct, hvW j, star_zero]
        simp [(Fin.castSucc_ne_last j).symm]
      · rw [Fin.snoc_last, Fin.snoc_castSucc, hvW i]
        simp [Fin.castSucc_ne_last i]
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, horth i j]
        simp [Fin.castSucc_inj]
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa [Fin.snoc_last] using hvs
      · simpa [Fin.snoc_castSucc] using heig i

omit [AssocScalar D] in
/-- Over `ℝ`, `ℂ` and `ℍ[ℝ]`, `Uᴴ U = 1` forces `U Uᴴ = 1` for square `U`. -/
theorem mul_conjTranspose_self_eq_one [FiniteDimensional ℝ D] {U : Matrix (Fin n) (Fin n) D}
    (hU : Uᴴ * U = 1) : U * Uᴴ = 1 := by
  let L : (Fin n → D) →ₗ[ℝ] (Fin n → D) :=
    { toFun := fun y => U *ᵥ y
      map_add' := Matrix.mulVec_add U
      map_smul' := fun r y => Matrix.mulVec_smul U r y }
  have hinj : Function.Injective L := by
    intro y y' h
    have h' : Uᴴ *ᵥ (U *ᵥ y) = Uᴴ *ᵥ (U *ᵥ y') := congrArg (Uᴴ *ᵥ ·) h
    simpa [Matrix.mulVec_mulVec, hU] using h'
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  refine Matrix.ext_of_mulVec_single fun i => ?_
  obtain ⟨y, hy⟩ := hsurj (Pi.single i 1)
  change U *ᵥ y = _ at hy
  rw [← hy, Matrix.mulVec_mulVec, Matrix.mul_assoc, hU, Matrix.mul_one, Matrix.one_mulVec]

/-- **Spectral theorem** for Hermitian matrices of any order over `ℝ`, `ℂ` and the real
quaternions `ℍ[ℝ]`: `A = U diag(t) Uᴴ` with `U` unitary and `t` real.  Paper Lemma 2.7(i),
associative cases (F. Zhang, *Quaternions and matrices of quaternions*, Linear Algebra Appl.
251 (1997), Theorem 5.3.6(c)). -/
theorem assocSpectral [FiniteDimensional ℝ D] [Nontrivial D] {A : Matrix (Fin n) (Fin n) D}
    (hA : A.IsHermitian) :
    ∃ (U : Matrix (Fin n) (Fin n) D) (t : Fin n → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      A = U * diagonal (fun i => algebraMap ℝ D (t i)) * Uᴴ := by
  obtain ⟨u, t, horth, heig⟩ := exists_orthonormal_eigenvectors hA n le_rfl
  let U : Matrix (Fin n) (Fin n) D := Matrix.of fun a j => u j a
  have hU : Uᴴ * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply]
    have := horth i j
    simp only [dotProduct, Pi.star_apply] at this
    rw [this, Matrix.one_apply]
  have hU' := mul_conjTranspose_self_eq_one hU
  have hAU : A * U = U * diagonal (fun i => algebraMap ℝ D (t i)) := by
    ext a j
    rw [Matrix.mul_diagonal]
    have := congrFun (heig j) a
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply] at this
    simp only [Matrix.mul_apply, U, Matrix.of_apply, this, smul_eq_mul_algebraMap]
  refine ⟨U, t, hU, hU', ?_⟩
  calc A = A * (U * Uᴴ) := by rw [hU', Matrix.mul_one]
    _ = U * diagonal (fun i => algebraMap ℝ D (t i)) * Uᴴ := by
      rw [← Matrix.mul_assoc, hAU]

end ProjectiveFaces.Assoc
