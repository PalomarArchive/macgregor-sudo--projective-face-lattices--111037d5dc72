module

public import ProjectiveFaces.ModelFaces.Classify

/-!
# The faces of `St 3 d` form a projective plane

For every allowed model of order three (`d = 1, 2, 4, 8`), the faces of the state space `St 3 d`
form a nondegenerate projective plane in the sense of `Incidence.PlaneFaces` (`modelPlane`): the
points are the trace-one idempotents (the extreme points), the line faces are the sets
`lineSet 3 d R` of states orthogonal to a trace-one idempotent `R`, the line through two points
`P ≠ Q` is that of the unique point orthogonal to both, and two lines `lineSet R`, `lineSet R'`
meet in the unique point orthogonal to `R` and `R'`.

Reference: the paper's description of the faces of `St_3(D)` after Definition 2.6 (projective
planes over `ℝ, ℂ, ℍ, 𝕆`); J. C. Baez, *The octonions*, Bull. Amer. Math. Soc. 39 (2002), §3.4.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.ModelFaces

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Spectral
  ProjectiveFaces.Minors ProjectiveFaces.Incidence

set_option linter.unusedSectionVars false

variable {d : ℕ}

theorem idem_mem_lineSet (h : Allowed 3 d) {X R : Mat 3} (hX : X ∈ Idem 3 d)
    (hXR : hinner X R = 0) : X ∈ lineSet 3 d R :=
  ⟨(allowedPackage h).idem_subset_st hX, hXR⟩

theorem lineSet_ne_st (h : Allowed 3 d) {R : Mat 3} (hR : R ∈ Idem 3 d) :
    lineSet 3 d R ≠ St 3 d := by
  intro e
  have : R ∈ lineSet 3 d R := by rw [e]; exact (allowedPackage h).idem_subset_st hR
  have h1 := this.2; rw [hinner_idem_self hR] at h1; exact one_ne_zero h1

/-- Two distinct trace-one idempotents orthogonal to `R`. -/
theorem two_on_line (h : Allowed 3 d) {R : Mat 3} (hR : R ∈ Idem 3 d) :
    ∃ a ∈ Idem 3 d, ∃ b ∈ Idem 3 d, hinner a R = 0 ∧ hinner b R = 0 ∧ a ≠ b := by
  obtain ⟨a, ha, b, hb, -, -, haR, hbR, -, hab, -, -⟩ := three_points h hR
  exact ⟨a, ha, b, hb, haR, hbR, hab⟩

theorem lineSet_injective (h : Allowed 3 d) {R R' : Mat 3} (hR : R ∈ Idem 3 d)
    (hR' : R' ∈ Idem 3 d) (hsub : lineSet 3 d R ⊆ lineSet 3 d R') : R = R' := by
  obtain ⟨a, ha, b, hb, haR, hbR, hab⟩ := two_on_line h hR
  obtain ⟨X, -, -, -, hu⟩ := join h ha hb hab
  have ha' := (hsub (idem_mem_lineSet h ha haR)).2
  have hb' := (hsub (idem_mem_lineSet h hb hbR)).2
  rw [hu R hR (by rw [hinner_comm]; exact haR) (by rw [hinner_comm]; exact hbR),
    hu R' hR' (by rw [hinner_comm]; exact ha') (by rw [hinner_comm]; exact hb')]

theorem isLineFace_lineSet (h : Allowed 3 d) {R : Mat 3} (hR : R ∈ Idem 3 d) :
    IsLineFace (St 3 d) (lineSet 3 d R) := by
  obtain ⟨a, ha, b, hb, haR, hbR, hab⟩ := two_on_line h hR
  refine ⟨isFaceOf_lineSet h hR, ⟨a, idem_mem_lineSet h ha haR⟩, lineSet_ne_st h hR,
    fun G hG hsub => ?_⟩
  rcases face_cases h hG with hE | ⟨P, -, hP⟩ | ⟨R', hR', hG'⟩ | hS
  · exact absurd (hE ▸ hsub (idem_mem_lineSet h ha haR)) (Set.notMem_empty a)
  · have e1 := hP ▸ hsub (idem_mem_lineSet h ha haR)
    have e2 := hP ▸ hsub (idem_mem_lineSet h hb hbR)
    exact absurd ((Set.mem_singleton_iff.1 e1).trans (Set.mem_singleton_iff.1 e2).symm) hab
  · left; subst hG'; rw [lineSet_injective h hR hR' hsub]
  · exact Or.inr hS

theorem isLineFace_iff (h : Allowed 3 d) {L : Set (Mat 3)} :
    IsLineFace (St 3 d) L ↔ ∃ R ∈ Idem 3 d, L = lineSet 3 d R := by
  refine ⟨fun hL => ?_, fun ⟨R, hR, hL⟩ => hL ▸ isLineFace_lineSet h hR⟩
  rcases face_cases h hL.1 with hE | ⟨P, hP, hPL⟩ | hl | hS
  · exact absurd hE hL.2.1.ne_empty
  · exfalso
    obtain ⟨R, hR, hRP, -, -⟩ : ∃ R ∈ Idem 3 d, hinner R P = 0 ∧ True ∧ True := by
      obtain ⟨F, hF, i, hi⟩ := exists_frame_of_idem h hP
      obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ i := ⟨i + 1, by simp⟩
      refine ⟨F j, hF.1 j, ?_, trivial, trivial⟩
      rw [← hi, hF.hinner_eq, ite_eq_right hj]
    have hP' : P ∈ lineSet 3 d R := idem_mem_lineSet h hP (by rw [hinner_comm]; exact hRP)
    have hsub : L ⊆ lineSet 3 d R := hPL ▸ Set.singleton_subset_iff.2 hP'
    rcases hL.2.2.2 _ (isFaceOf_lineSet h hR) hsub with e | e
    · obtain ⟨a, ha, b, hb, haR, hbR, hab⟩ := two_on_line h hR
      have e1 : a ∈ L := e ▸ idem_mem_lineSet h ha haR
      have e2 : b ∈ L := e ▸ idem_mem_lineSet h hb hbR
      rw [hPL] at e1 e2
      exact hab ((Set.mem_singleton_iff.1 e1).trans (Set.mem_singleton_iff.1 e2).symm)
    · exact lineSet_ne_st h hR e
  · exact hl
  · exact absurd hS hL.2.2.1

/-- **The faces of `St 3 d` form a projective plane** (`d = 1, 2, 4, 8`). -/
theorem modelPlane (h : Allowed 3 d) : PlaneFaces (St 3 d) := by
  have pkg := allowedPackage h
  have hext := (idempotentExtreme h ((diagFrame (one_le_of_allowed h)).1 0)).2.2.2
  refine ⟨fun F hF hne hFS => ?_, fun p hp q hq hpq => ?_, fun L L' hL hL' hLL' => ?_,
    fun L hL => ?_, ?_⟩
  · rcases face_cases h hF with hE | ⟨P, -, hP⟩ | ⟨R, hR, hFR⟩ | hS
    · exact absurd hE hne.ne_empty
    · exact Or.inl ⟨hF, P, hP⟩
    · exact Or.inr (hFR ▸ isLineFace_lineSet h hR)
    · exact absurd hS hFS
  · rw [hext] at hp hq
    obtain ⟨R, hR, hRp, hRq, hu⟩ := join h hp hq hpq
    refine ⟨lineSet 3 d R, ⟨isLineFace_lineSet h hR,
      idem_mem_lineSet h hp (by rw [hinner_comm]; exact hRp),
      idem_mem_lineSet h hq (by rw [hinner_comm]; exact hRq)⟩, fun L' ⟨hL', hpL, hqL⟩ => ?_⟩
    obtain ⟨R', hR', rfl⟩ := (isLineFace_iff h).1 hL'
    rw [hu R' hR' (by rw [hinner_comm]; exact hpL.2) (by rw [hinner_comm]; exact hqL.2)]
  · obtain ⟨R, hR, rfl⟩ := (isLineFace_iff h).1 hL
    obtain ⟨R', hR', rfl⟩ := (isLineFace_iff h).1 hL'
    have hne : R ≠ R' := fun e => hLL' (by rw [e])
    obtain ⟨X, hX, hXR, hXR', hu⟩ := join h hR hR' hne
    refine ⟨X, ⟨hext ▸ hX, idem_mem_lineSet h hX hXR, idem_mem_lineSet h hX hXR'⟩,
      fun Y ⟨hY, hYL, hYL'⟩ => ?_⟩
    rw [hext] at hY
    exact hu Y hY hYL.2 hYL'.2
  · obtain ⟨R, hR, rfl⟩ := (isLineFace_iff h).1 hL
    obtain ⟨a, ha, b, hb, c, hc, haR, hbR, hcR, hab, hac, hbc⟩ := three_points h hR
    rw [hext]
    exact ⟨a, b, c, ha, hb, hc, idem_mem_lineSet h ha haR, idem_mem_lineSet h hb hbR,
      idem_mem_lineSet h hc hcR, hab, hac, hbc⟩
  · have hfr := diagFrame (n := 3) (d := d) (one_le_of_allowed h)
    refine ⟨lineSet 3 d (diagUnit 3 0), lineSet 3 d (diagUnit 3 1), isLineFace_lineSet h (hfr.1 0),
      isLineFace_lineSet h (hfr.1 1), fun e => ?_⟩
    exact absurd (lineSet_injective h (hfr.1 0) (hfr.1 1) e.le) (frame_ne hfr (by decide))

end ProjectiveFaces.ModelFaces
