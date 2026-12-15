module

public import ProjectiveFaces.ModelFaces.Join

/-!
# The faces of `St 3 d`

Every face of the state space `St 3 d` of an allowed model of order three is empty, a single
trace-one idempotent, the line `lineSet R = {A ∈ St 3 d | ⟨A, R⟩ = 0}` of a trace-one idempotent
`R`, or all of `St 3 d` (`face_cases`). A face containing two distinct trace-one idempotents
`P ≠ Q` is the line of their orthogonal point `R` unless it is everything; a face with at most one
trace-one idempotent is empty or that point.

Reference: the paper's description of the faces of `St_3(D)` after Definition 2.6 (the faces are
the states supported on the subspaces, and for `𝕆` the spectral description);
E. M. Alfsen and F. W. Shultz, *Geometry of state spaces of operator algebras*, Birkhäuser 2003,
Theorem 5.32 (faces of JB-algebra state spaces are the norm-closed ones given by projections).
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.ModelFaces

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Spectral
  ProjectiveFaces.Minors ProjectiveFaces.Incidence

set_option linter.unusedSectionVars false

variable {n d : ℕ}

theorem frame_ne {G : Fin n → Mat n} (hG : IsFrame n d G) {i j : Fin n} (hij : i ≠ j) :
    G i ≠ G j := by
  intro e
  have h1 := hG.hinner_eq i i
  have h2 := hG.hinner_eq i j
  rw [ite_eq_left rfl] at h1; rw [ite_eq_right hij, ← e, h1] at h2
  exact one_ne_zero h2

theorem frame_coeff_sum {A : Mat n} (hA : A ∈ St n d) {G : Fin n → Mat n} (hG : IsFrame n d G)
    {s : Fin n → ℝ} (hAG : A = ∑ i, s i • G i) : ∑ i, s i = 1 := by
  rw [← hG.htr_sum_eq, ← hAG]; exact hA.2

theorem half_mem {F : Set (Mat n)} (hF : IsFaceOf (St n d) F) {X Y : Mat n} (hX : X ∈ F)
    (hY : Y ∈ F) : (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y ∈ F :=
  hF.1 hX hY (by norm_num) (by norm_num) (by norm_num)

theorem hinner_half (X Y Z : Mat n) :
    hinner ((1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y) Z = hinner X Z / 2 + hinner Y Z / 2 := by
  rw [hinner_add_left', hinner_smul_left, hinner_smul_left]; ring

/-- A face that is not everything: each of its elements is orthogonal to a trace-one idempotent of
its spectral decomposition (a zero coefficient). -/
theorem exists_zero_coeff (h : Allowed n d) {F : Set (Mat n)} (hF : IsFaceOf (St n d) F)
    (hS : F ≠ St n d) {A : Mat n} (hA : A ∈ F) :
    ∃ G : Fin n → Mat n, IsFrame n d G ∧ ∃ s : Fin n → ℝ, A = ∑ i, s i • G i ∧
      (∀ i, 0 ≤ s i) ∧ ∃ j, s j = 0 := by
  have pkg := allowedPackage h
  obtain ⟨s, G, hG, hAG, hs⟩ := pkg.spectral_pos (hF.2.1 hA).1
  refine ⟨G, hG, s, hAG, hs, ?_⟩
  by_contra hc; push Not at hc
  exact hS (face_eq_st_of_pos h hF hA hG hAG fun i => lt_of_le_of_ne (hs i) (hc i).symm)

/-- In a proper face containing two distinct trace-one idempotents `P, Q`, every element is
orthogonal to their orthogonal point `R`. -/
theorem face_sub_line (h : Allowed 3 d) {F : Set (Mat 3)} (hF : IsFaceOf (St 3 d) F)
    (hS : F ≠ St 3 d) {P Q R : Mat 3} (hP : P ∈ F) (hQ : Q ∈ F) (hPi : P ∈ Idem 3 d)
    (hQi : Q ∈ Idem 3 d)
    (huniq : ∀ R' ∈ Idem 3 d, hinner R' P = 0 → hinner R' Q = 0 → R' = R) :
    ∀ B ∈ F, hinner B R = 0 := by
  have pkg := allowedPackage h
  intro B hB
  set M := (1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q
  have hM : M ∈ F := half_mem hF hP hQ
  have hN : (1 / 2 : ℝ) • M + (1 / 2 : ℝ) • B ∈ F := half_mem hF hM hB
  obtain ⟨G, hG, s, hNG, hs, j, hj⟩ := exists_zero_coeff h hF hS hN
  have hz : hinner ((1 / 2 : ℝ) • M + (1 / 2 : ℝ) • B) (G j) = 0 := by
    rw [hNG, hG.hinner_sum_eq, hj]
  rw [hinner_half, hinner_half] at hz
  have hGj := hG.1 j
  have e1 := hinner_nonneg_st h hGj (pkg.idem_subset_st hPi)
  have e2 := hinner_nonneg_st h hGj (pkg.idem_subset_st hQi)
  have e3 := hinner_nonneg_st h hGj (hF.2.1 hB)
  have hRj : G j = R := huniq _ hGj (by rw [hinner_comm]; linarith)
    (by rw [hinner_comm]; linarith)
  rw [← hRj]; linarith

/-- A face containing two distinct trace-one idempotents orthogonal to `R` contains
`(I - R)/2`, provided it is proper. -/
theorem half_compl_mem (h : Allowed 3 d) {F : Set (Mat 3)} (hF : IsFaceOf (St 3 d) F)
    (hS : F ≠ St 3 d) {P Q R : Mat 3} (hP : P ∈ F) (hQ : Q ∈ F) (hPi : P ∈ Idem 3 d)
    (hQi : Q ∈ Idem 3 d)
    (huniq : ∀ R' ∈ Idem 3 d, hinner R' P = 0 → hinner R' Q = 0 → R' = R) :
    (1 / 2 : ℝ) • (hone 3 - R) ∈ F := by
  have pkg := allowedPackage h
  set M := (1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q
  have hM : M ∈ F := half_mem hF hP hQ
  obtain ⟨G, hG, s, hMG, hs, j, hj⟩ := exists_zero_coeff h hF hS hM
  have hzero : ∀ k, s k = 0 → G k = R := fun k hk => by
    have hz : hinner M (G k) = 0 := by rw [hMG, hG.hinner_sum_eq, hk]
    rw [hinner_half] at hz
    have e1 := hinner_nonneg_st h (hG.1 k) (pkg.idem_subset_st hPi)
    have e2 := hinner_nonneg_st h (hG.1 k) (pkg.idem_subset_st hQi)
    exact huniq _ (hG.1 k) (by rw [hinner_comm]; linarith) (by rw [hinner_comm]; linarith)
  have hin : ∀ k, k ≠ j → G k ∈ F := fun k hk => by
    have hpos : 0 < s k := by
      refine lt_of_le_of_ne (hs k) fun e => ?_
      exact frame_ne hG hk (by rw [hzero k e.symm, hzero j hj])
    exact mem_face_of_coeff h hF hM hG hMG hs hpos
  have hsum : G 0 + G 1 + G 2 = hone 3 := by
    rw [← hG.2.2, Fin.sum_univ_three]
  have hRj := hzero j hj
  fin_cases j
  · have hR' : G 0 = R := hRj
    have : hone 3 - R = G 1 + G 2 := by rw [← hsum, ← hR']; abel
    rw [this, smul_add]; exact half_mem hF (hin 1 (by decide)) (hin 2 (by decide))
  · have hR' : G 1 = R := hRj
    have : hone 3 - R = G 0 + G 2 := by rw [← hsum, ← hR']; abel
    rw [this, smul_add]; exact half_mem hF (hin 0 (by decide)) (hin 2 (by decide))
  · have hR' : G 2 = R := hRj
    have : hone 3 - R = G 0 + G 1 := by rw [← hsum, ← hR']; abel
    rw [this, smul_add]; exact half_mem hF (hin 0 (by decide)) (hin 1 (by decide))

/-- A state is a convex combination of the trace-one idempotents of its spectral decomposition with
positive coefficients; so a convex set containing those contains the state. -/
theorem mem_of_coeff_mem {F : Set (Mat n)} (hF : Convex ℝ F) {A : Mat n} (hA : A ∈ St n d)
    {G : Fin n → Mat n} (hG : IsFrame n d G) {s : Fin n → ℝ} (hAG : A = ∑ i, s i • G i)
    (hs : ∀ i, 0 ≤ s i) (hin : ∀ i, 0 < s i → G i ∈ F) : A ∈ F := by
  have hs1 := frame_coeff_sum hA hG hAG
  have e1 : ∑ i ∈ Finset.univ.filter (fun i => s i ≠ 0), s i • G i = ∑ i, s i • G i :=
    Finset.sum_filter_of_ne fun i _ hi => fun e => hi (by rw [e, zero_smul])
  have e2 : ∑ i ∈ Finset.univ.filter (fun i => s i ≠ 0), s i = ∑ i, s i :=
    Finset.sum_filter_of_ne fun i _ hi => hi
  rw [hAG, ← e1]
  refine hF.sum_mem (fun i _ => hs i) (by rw [e2, hs1]) fun i hi => hin i ?_
  exact lt_of_le_of_ne (hs i) (Finset.mem_filter.1 hi).2.symm

/-- **Faces of `St 3 d`.** -/
theorem face_cases (h : Allowed 3 d) {F : Set (Mat 3)} (hF : IsFaceOf (St 3 d) F) :
    F = ∅ ∨ (∃ P ∈ Idem 3 d, F = {P}) ∨ (∃ R ∈ Idem 3 d, F = lineSet 3 d R) ∨ F = St 3 d := by
  have pkg := allowedPackage h
  by_cases hS : F = St 3 d
  · exact Or.inr (Or.inr (Or.inr hS))
  by_cases two : ∃ P ∈ Idem 3 d, P ∈ F ∧ ∃ Q ∈ Idem 3 d, Q ∈ F ∧ P ≠ Q
  · obtain ⟨P, hPi, hP, Q, hQi, hQ, hPQ⟩ := two
    obtain ⟨R, hR, hRP, hRQ, huniq⟩ := join h hPi hQi hPQ
    refine Or.inr (Or.inr (Or.inl ⟨R, hR, Set.Subset.antisymm
      (fun B hB => ⟨hF.2.1 hB, face_sub_line h hF hS hP hQ hPi hQi huniq B hB⟩) ?_⟩))
    have hhalf := half_compl_mem h hF hS hP hQ hPi hQi huniq
    have hX : ∀ X ∈ Idem 3 d, hinner X R = 0 → X ∈ F := fun X hXi hXR => by
      have hX' := compl_idem h hR hXi hXR
      have e : (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • (hone 3 - R - X) =
          (1 / 2 : ℝ) • (hone 3 - R) := by
        rw [← smul_add]; congr 1; abel
      exact hF.2.2 (pkg.idem_subset_st hXi) (pkg.idem_subset_st hX') hhalf
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, e⟩
    intro B hB
    obtain ⟨u, H, hH, hBH, hu⟩ := pkg.spectral_pos hB.1.1
    refine mem_of_coeff_mem hF.1 hB.1 hH hBH hu fun i hi => hX _ (hH.1 i) ?_
    have h0 : ∑ k, u k * hinner (H k) R = 0 := by
      rw [← hB.2, hBH, hinner_sum_left]
    have hnn : ∀ k ∈ Finset.univ, 0 ≤ u k * hinner (H k) R := fun k _ =>
      mul_nonneg (hu k) (hinner_nonneg_st h hR (pkg.idem_subset_st (hH.1 k)))
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 i (Finset.mem_univ i)
    exact (mul_eq_zero.1 this).resolve_left hi.ne'
  push Not at two
  -- every element of `F` is a trace-one idempotent in `F`
  have hpt : ∀ A ∈ F, A ∈ Idem 3 d := fun A hA => by
    have hAst := hF.2.1 hA
    obtain ⟨s, G, hG, hAG, hs⟩ := pkg.spectral_pos hAst.1
    have hs1 := frame_coeff_sum hAst hG hAG
    obtain ⟨i, hi⟩ : ∃ i, 0 < s i := by
      by_contra hc; push Not at hc
      have : ∑ i, s i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hc i) (hs i)
      linarith
    have hGi := mem_face_of_coeff h hF hA hG hAG hs hi
    have hk : ∀ k, k ≠ i → s k = 0 := fun k hk => by
      refine le_antisymm ?_ (hs k)
      by_contra hc; push Not at hc
      exact frame_ne hG hk (two _ (hG.1 k) (mem_face_of_coeff h hF hA hG hAG hs hc) _ (hG.1 i)
        hGi)
    have hsi : s i = 1 := by
      rw [← hs1, Finset.sum_eq_single i (fun k _ hki => hk k hki) (by simp)]
    have : hinner (G i) A = 1 := by rw [hinner_comm, hAG, hG.hinner_sum_eq, hsi]
    rw [pkg.eq_of_hinner_eq_one (hG.1 i) hAst this]; exact hG.1 i
  rcases Set.eq_empty_or_nonempty F with hE | ⟨A, hA⟩
  · exact Or.inl hE
  · refine Or.inr (Or.inl ⟨A, hpt A hA, Set.eq_singleton_iff_unique_mem.2 ⟨hA, fun B hB => ?_⟩⟩)
    exact two _ (hpt B hB) hB _ (hpt A hA) hA

end ProjectiveFaces.ModelFaces
