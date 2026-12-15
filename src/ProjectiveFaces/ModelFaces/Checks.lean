module

public import ProjectiveFaces.ModelFaces.Flats
public import ProjectiveFaces.ModelFaces.Zeros

/-!
# Checks for the model faces

Non-vacuity of the hypotheses of the main statements and boundary cases: the normalization
point `I/3` satisfies the hypotheses of `commonZeroModel` in every model of order three, so `E`
is nonempty; the line of the zero matrix is all of `St 3 d` (the idempotent hypothesis of
`isLineFace_lineSet` is needed); the octonionic plane is covered.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.ModelFaces.Checks

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Spectral
  ProjectiveFaces.Minors ProjectiveFaces.Incidence ProjectiveFaces.ModelFaces

variable {d : ℕ}

/-- The centre `I/3` as an element of `Herm 3 d`. -/
def centre (h : Allowed 3 d) : hermSub 3 d :=
  ⟨(1 / 3 : ℝ) • hone 3, (hermSub 3 d).smul_mem _ (hone_herm h)⟩

theorem centre_st (h : Allowed 3 d) : ((centre h : hermSub 3 d) : Mat 3) ∈ St 3 d := by
  refine ⟨?_, ?_⟩
  · have hfr := diagFrame (n := 3) (d := d) (one_le_of_allowed h)
    show (1 / 3 : ℝ) • hone 3 ∈ PosCone 3 d
    rw [← hfr.2.2, Finset.smul_sum]
    exact (allowedPackage h).sum_mem _ _ _ (fun _ _ => by norm_num) fun i _ => hfr.1 i
  · show htr ((1 / 3 : ℝ) • hone 3) = 1
    rw [htr_smul, htr_hone3]; norm_num

theorem centre_pos (h : Allowed 3 d) :
    ∀ R ∈ Idem 3 d, 0 < hinner ((centre h : hermSub 3 d) : Mat 3) R := fun R hR => by
  show 0 < hinner ((1 / 3 : ℝ) • hone 3) R
  rw [hinner_smul_left, hinner_hone, hR.2.2]; norm_num

/-- The hypotheses of `commonZeroModel` hold at `c = I/3`, for every allowed `d`. -/
example (h : Allowed 3 d) := commonZeroModel h (centre h) (centre_st h) (centre_pos h)

/-- `E` is nonempty: the diagonal units `E₀₀ ≠ E₁₁` are common zeros of one of its members. -/
example (h : Allowed 3 d) : (suppE (centre h)).Nonempty := by
  have hfr := diagFrame (n := 3) (d := d) (one_le_of_allowed h)
  obtain ⟨ℓ, hℓ, -⟩ := (commonZeroModel h (centre h) (centre_st h) (centre_pos h)).1
    ⟨diagUnit 3 0, (hfr.1 0).1⟩ ⟨diagUnit 3 1, (hfr.1 1).1⟩ (hfr.1 0) (hfr.1 1)
    (fun e => frame_ne hfr (by decide : (0 : Fin 3) ≠ 1) (congrArg Subtype.val e))
  exact ⟨ℓ, hℓ⟩

/-- Junk value: without the idempotent hypothesis, `lineSet 3 d 0` is everything, not a line. -/
example : lineSet 3 d 0 = St 3 d := by
  ext A
  simp only [lineSet, Set.mem_ofPred_eq, and_iff_left_iff_imp]
  intro _
  rw [← hinnerBil_apply, map_zero]

/-- The octonionic projective plane is covered by `modelPlane` and `modelFlats`. -/
example : PlaneFaces (St 3 8) := modelPlane (Or.inr ⟨rfl, rfl⟩)

example : FaceModular (modelBody 8) := modelModular (Or.inr ⟨rfl, rfl⟩)

/-- Theorem A's hypotheses for `St 3 1` with `r = 2`. -/
example : ∃ (N : ℕ) (K : Set (U N)), K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧
    ∃ (P : Type) (ℒ : Set (Set P)), IsProjectiveSpace ℒ ∧ 2 ≤ 2 ∧ HasProjDim ℒ 2 ∧
      Nonempty (Flat ℒ ≃o Face K) := by
  obtain ⟨N, K, h1, h2, h3, -, P, ℒ, h4, h5, h6⟩ := modelFlats_st31
  exact ⟨N, K, h1, h2, h3, P, ℒ, h4, le_rfl, h5, h6⟩

end ProjectiveFaces.ModelFaces.Checks
