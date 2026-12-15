module

public import ProjectiveFaces.Minors.Basic

/-!
# Trace-one idempotents satisfy the minor identities

The remaining half of the paper's Lemma 2.7(ii): every trace-one idempotent `P` of an allowed
model satisfies the minor identities. Over `ℝ, ℂ, ℍ` the matrix bridge writes `P = u u*` for a unit
column `u`, and the identities are those of a dyad. In order three (in particular over `𝕆`) they
follow from `P² = P` alone: the diagonal of `P² = P` gives `Σ_{j≠i} |p_{ij}|² = cᵢ(1 - cᵢ)`, whence
`|p_{ij}|² = cᵢ cⱼ`, and the off-diagonal entries give `p_{ik} p_{kj} = c_k p_{ij}`.

Reference: the paper's Lemma 2.7(ii) and its proof.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Minors

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Spectral
  Matrix

set_option linter.unusedSectionVars false

variable {n d : ℕ}

/-! ### Order three -/

theorem sum_fin_three {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : ∑ m, f m = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk ⊢ <;> abel

theorem exists_third {i j : Fin 3} (h : i ≠ j) : ∃ k, i ≠ k ∧ j ≠ k := by
  have hi := i.isLt; have hj := j.isLt
  have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
  refine ⟨⟨3 - i.val - j.val, by omega⟩, fun e => ?_, fun e => ?_⟩ <;>
    · have := congrArg Fin.val e; simp only at this; omega

/-- In order three, a trace-one idempotent satisfies the minor identities (any coefficients). -/
theorem minors_of_idem_three {P : Mat 3} (hP : P ∈ Idem 3 d) : MinorEqs P := by
  have hH := hP.1
  have hsq : mmul P P = P := by rw [← jprod_self]; exact hP.2.1
  set c : Fin 3 → ℝ := fun i => (P i i).1.re with hc
  have hdiag : ∀ i, P i i = c i • cone := fun i => herm_diag hH i
  have hconj : ∀ i j, P j i = cconj (P i j) := fun i j => hH.2 i j
  have hent : ∀ i j, P i j = ∑ k, cmul (P i k) (P k j) := fun i j =>
    (congrFun (congrFun hsq i) j).symm
  have hs : ∀ i j, csq (P j i) = csq (P i j) := fun i j => by rw [hconj, csq_cconj]
  have hii : ∀ i, csq (P i i) = c i ^ 2 := fun i => by rw [hdiag, csq_smul_cone]
  have hdg : ∀ i, c i = ∑ k, csq (P i k) := fun i => by
    have hsum : ∑ k, cmul (P i k) (P k i) = (∑ k, csq (P i k)) • cone := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun k _ => by rw [hconj i k]; exact (cmul_cconj_self _).1
    have : (P i i).1.re = (∑ k, cmul (P i k) (P k i)).1.re := by rw [← hent i i]
    rw [hsum, re_smul_cone] at this
    exact this
  have htr1 : ∑ i, c i = 1 := hP.2.2
  have h1 : ∀ i j, i ≠ j → c i * c j = csq (P i j) := fun i j hij => by
    obtain ⟨k, hik, hjk⟩ := exists_third hij
    have e1 := hdg i; rw [sum_fin_three _ hij hik hjk, hii] at e1
    have e2 := hdg j; rw [sum_fin_three _ (Ne.symm hij) hjk hik, hii, hs i j] at e2
    have e3 := hdg k
    rw [sum_fin_three _ (Ne.symm hik) (Ne.symm hjk) hij, hii, hs i k, hs j k] at e3
    have et := htr1; rw [sum_fin_three _ hij hik hjk] at et
    linear_combination (1 / 2 : ℝ) * (e1 + e2 - e3) + (1 / 2 : ℝ) * (c i + c j - c k) * et
  refine ⟨fun i j => ?_, fun i j k => ?_⟩
  · show c i * c j = csq (P i j)
    by_cases hij : i = j
    · subst hij; rw [hii]; ring
    · exact h1 i j hij
  · show c k • P i j = cmul (P i k) (P k j)
    by_cases hki : k = i
    · subst hki; rw [hdiag k, cmul_smul_cone_left]
    by_cases hkj : k = j
    · subst hkj; rw [hdiag k, cmul_smul_cone_right]
    by_cases hij : i = j
    · subst hij
      rw [hconj i k, (cmul_cconj_self _).1, ← h1 i k (Ne.symm hki), hdiag i, smul_smul,
        mul_comm]
    · have e := hent i j
      rw [sum_fin_three _ hij (Ne.symm hki) (Ne.symm hkj), hdiag i, hdiag j,
        cmul_smul_cone_left, cmul_smul_cone_right] at e
      have et := htr1; rw [sum_fin_three _ hij (Ne.symm hki) (Ne.symm hkj)] at et
      rw [show c k = 1 - c i - c j by linarith]
      linear_combination (norm := module) e

/-! ### The associative models -/

section Assoc

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [StarRing D]
  [ProjectiveFaces.Assoc.AssocScalar D]

theorem csq_toLin (f : MatEmb D d) (y : D) :
    csq (f.toLin y) = ProjectiveFaces.Assoc.re (y * star y) := by
  rw [csq, ← re_cmul_cconj, ← f.map_star, ← f.map_mul, f.map_re]

theorem mul_star_mul_eq (x y z : D) :
    (x * star y) * (y * star z) = ‖y‖ ^ 2 • (x * star z) := by
  calc (x * star y) * (y * star z) = (x * (star y * y)) * star z := by simp only [mul_assoc]
    _ = (x * algebraMap ℝ D (‖y‖ ^ 2)) * star z := by
        rw [ProjectiveFaces.Assoc.star_mul_self']
    _ = ‖y‖ ^ 2 • (x * star z) := by
        rw [← Algebra.commutes, ← Algebra.smul_def, smul_mul_assoc]

variable [FiniteDimensional ℝ D] [Nontrivial D]

/-- Over `ℝ, ℂ, ℍ`, a trace-one idempotent satisfies the minor identities. -/
theorem minors_of_idem_assoc (f : MatEmb D d) {P : Mat n} (hP : P ∈ Idem n d) : MinorEqs P := by
  obtain ⟨A, rfl⟩ := exists_matMap f hP.1.1
  obtain ⟨hH, hAA, hre⟩ := (matMap_mem_idem_iff f A).1 hP
  obtain ⟨x, -, rfl⟩ :=
    (ProjectiveFaces.Assoc.traceOne_idempotent_iff hH).1 ⟨hAA, trace_eq_one_of_re hH hre⟩
  have hentry : ∀ i j, matMap f (vecMulVec x (star x)) i j = f.toLin (x i * star (x j)) :=
    fun i j => by simp [vecMulVec_apply]
  refine ⟨fun i j => ?_, fun i j k => ?_⟩
  · rw [hentry, hentry, hentry, f.map_re, f.map_re, csq_toLin, star_mul, star_star,
      mul_star_mul_eq, map_smul, smul_eq_mul, ProjectiveFaces.Assoc.re_mul_star_self,
      ProjectiveFaces.Assoc.re_mul_star_self]
    ring
  · rw [hentry, hentry, hentry, hentry, f.map_re, ← f.map_mul, mul_star_mul_eq, map_smul,
      ProjectiveFaces.Assoc.re_mul_star_self]

end Assoc

/-- **Trace-one idempotents satisfy the minor identities**, in every allowed model. -/
theorem minors_of_idem (h : Allowed n d) {P : Mat n} (hP : P ∈ Idem n d) : MinorEqs P := by
  rcases h with ⟨-, h | h | h⟩ | ⟨rfl, rfl⟩
  · subst h; exact minors_of_idem_assoc matReal hP
  · subst h; exact minors_of_idem_assoc matComplex hP
  · subst h; exact minors_of_idem_assoc matQuat hP
  · exact minors_of_idem_three hP

theorem one_le_of_allowed (h : Allowed n d) : 1 ≤ d := by
  rcases h with ⟨-, h | h | h⟩ | ⟨-, h⟩ <;> omega

theorem pos_of_allowed (h : Allowed n d) : 0 < n := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

theorem dsub_of_allowed (h : Allowed n d) : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 := by
  rcases h with ⟨-, h | h | h⟩ | ⟨-, h⟩ <;> omega

/-- The dyad of a column of an allowed model with one entry equal to `1` satisfies the minor
identities. -/
theorem minors_dyad (h : Allowed n d) {ξ : Fin n → Coef} (hξ : ∀ i, ξ i ∈ coef d) {k : Fin n}
    (hk : ξ k = cone) : MinorEqs (dyad ξ) := by
  refine ⟨dyad_minors_one ξ, ?_⟩
  rcases h with ⟨-, h⟩ | ⟨rfl, -⟩
  · have h4 : d ≤ 4 := by omega
    exact dyad_minors_two_assoc fun i => coef_mono h4 (hξ i)
  · exact dyad_minors_two_three hk

theorem dyad_ne_zero {ξ : Fin n → Coef} {k : Fin n} (hk : ξ k = cone) : dyad ξ ≠ 0 := by
  intro h0
  have := congrFun (congrFun h0 k) k
  rw [dyad_diag, hk, csq_cone, one_smul] at this
  exact cone_ne_zero this

end ProjectiveFaces.Minors
