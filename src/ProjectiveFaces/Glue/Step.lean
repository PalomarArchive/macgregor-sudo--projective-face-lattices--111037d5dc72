module

public import ProjectiveFaces.Glue.Column

/-!
# Arrays of order `m + 1` with a distinguished last index

Matrix facts for the induction step of the proof of Theorem 5.2 (Lemma 2.7(ii) of the paper):
`pad M` adds a zero last row and column, and preserves the minor identities; a trace-one
idempotent of order `m + 1` either has zero last diagonal entry, and is then the padding of a
trace-one idempotent of order `m`, or a positive last diagonal entry `α`, and is then `α` times the
dyad of its last column divided by `α`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Glue

open ProjectiveFacesTargets (Coef Mat cmul cconj coef Herm Idem htr Allowed)
open ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Minors

variable {m d : ℕ}

/-- The array of order `m + 1` with top-left block `M` and zero last row and column. -/
def pad (M : Mat m) : Mat (m + 1) :=
  fun i j => Fin.lastCases 0 (fun i' => Fin.lastCases 0 (fun j' => M i' j') j) i

@[simp] theorem pad_cs (M : Mat m) (i j : Fin m) : pad M i.castSucc j.castSucc = M i j := by
  simp [pad]

@[simp] theorem pad_last_left (M : Mat m) (j : Fin (m + 1)) : pad M (Fin.last m) j = 0 := by
  simp [pad]

@[simp] theorem pad_last_right (M : Mat m) (i : Fin (m + 1)) : pad M i (Fin.last m) = 0 := by
  induction i using Fin.lastCases <;> simp [pad]

/-- The top-left block of order `m` of an array of order `m + 1`. -/
def restr (A : Mat (m + 1)) : Mat m := fun i j => A i.castSucc j.castSucc

theorem csq_zero0 : csq (0 : Coef) = 0 := csq_eq_zero_iff.2 rfl

theorem minors_pad {M : Mat m} (h : MinorEqs M) : MinorEqs (pad M) := by
  constructor
  · intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [csq_zero0, h.1]
  · intro i j k
    induction k using Fin.lastCases
    · simp [cmul_zero_left]
    · induction i using Fin.lastCases
      · simp [cmul_zero_left]
      · induction j using Fin.lastCases
        · simp [cmul_zero_right]
        · simp [h.2]

theorem minors_restr {A : Mat (m + 1)} (h : MinorEqs A) : MinorEqs (restr A) :=
  ⟨fun _ _ => h.1 _ _, fun _ _ _ => h.2 _ _ _⟩

theorem herm_restr {A : Mat (m + 1)} (h : A ∈ Herm (m + 1) d) : restr A ∈ Herm m d :=
  ⟨fun _ _ => h.1 _ _, fun _ _ => h.2 _ _⟩

/-- Two Hermitian arrays agreeing on and above the diagonal are equal. -/
theorem eq_of_upper {k : ℕ} {M M' : Mat k} (hM : ∀ i j, M j i = cconj (M i j))
    (hM' : ∀ i j, M' j i = cconj (M' i j)) (h : ∀ i j, i ≤ j → M i j = M' i j) : M = M' := by
  funext i j
  rcases le_total i j with hij | hij
  · exact h i j hij
  · rw [hM j i, hM' j i, h j i hij]

/-- A trace-one idempotent of order `m + 1` with zero last diagonal entry is the padding of a
trace-one idempotent of order `m` (Lemma 2.7(ii)). -/
theorem idem_corner_zero (hA : Allowed (m + 1) d) (hAm : Allowed m d) {A : Mat (m + 1)}
    (hI : A ∈ Idem (m + 1) d) (h0 : (A (Fin.last m) (Fin.last m)).1.re = 0) :
    restr A ∈ Idem m d ∧ A = pad (restr A) := by
  have hmA := minors_of_idem hA hI
  have hcol : ∀ i, A i (Fin.last m) = 0 := fun i => by
    have := hmA.1 i (Fin.last m)
    rw [h0, mul_zero] at this
    exact csq_eq_zero_iff.1 this.symm
  have hrow : ∀ j, A (Fin.last m) j = 0 := fun j => by
    rw [hI.1.2 j (Fin.last m), hcol, cconj_zero]
  have hpad : A = pad (restr A) := by
    funext i j
    induction i using Fin.lastCases with
    | last => simp [hrow]
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp [hcol]
      | cast j => simp [restr]
  refine ⟨?_, hpad⟩
  obtain ⟨t, P, hP, hAP⟩ := (rankOne_eq hAm).ge ⟨herm_restr hI.1, minors_restr hmA⟩
  have htrA : htr (restr A) = 1 := by
    have := hI.2.2
    simp only [htr, Fin.sum_univ_castSucc, h0, add_zero] at this
    exact this
  rw [hAP, htr_smul, hP.2.2, mul_one] at htrA
  rw [hAP, htrA, one_smul]; exact hP

/-- A trace-one idempotent of order `m + 1` with nonzero last diagonal entry `α` is positive there
and equals `α ζ ζ*` for its last column `ζ` divided by `α` (Lemma 2.7(ii)). -/
theorem idem_corner_pos (hA : Allowed (m + 1) d) {A : Mat (m + 1)} (hI : A ∈ Idem (m + 1) d)
    (h0 : (A (Fin.last m) (Fin.last m)).1.re ≠ 0) :
    let α := (A (Fin.last m) (Fin.last m)).1.re
    0 < α ∧ (∀ i, α⁻¹ • A i (Fin.last m) ∈ coef d) ∧
      α⁻¹ • A (Fin.last m) (Fin.last m) = cone ∧
      A = α • dyad fun i => α⁻¹ • A i (Fin.last m) := by
  intro α
  have hm := minors_of_idem hA hI
  have hH := hI.1
  have hα : 0 ≤ α := by
    have hs : ∑ i, (A i i).1.re * α = ∑ i, csq (A i (Fin.last m)) :=
      Finset.sum_congr rfl fun i _ => hm.1 i (Fin.last m)
    rw [← Finset.sum_mul] at hs
    have h1 : ∑ i, (A i i).1.re = 1 := hI.2.2
    rw [h1, one_mul] at hs
    rw [hs]; exact Finset.sum_nonneg fun i _ => csq_nonneg _
  refine ⟨lt_of_le_of_ne hα (Ne.symm h0), fun i => (coefSub d).smul_mem _ (hH.1 i _), ?_, ?_⟩
  · rw [herm_diag hH (Fin.last m), smul_smul, inv_mul_cancel₀ h0, one_smul]
  · funext i j
    simp only [dyad, Matrix.smul_apply, cconj_smul, cmul_smul_left, cmul_smul_right]
    rw [← hH.2 j (Fin.last m), ← hm.2 i j (Fin.last m), smul_smul, smul_smul, smul_smul]
    have hα0 : α ≠ 0 := h0
    have hc : α * α⁻¹ * α⁻¹ * α = 1 := by field_simp
    exact (by rw [hc, one_smul] : A i j = (α * α⁻¹ * α⁻¹ * α) • A i j)

end ProjectiveFaces.Glue
