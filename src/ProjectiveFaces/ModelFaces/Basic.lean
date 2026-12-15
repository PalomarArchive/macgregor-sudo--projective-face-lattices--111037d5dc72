module

public import ProjectiveFaces.Minors
public import ProjectiveFaces.Incidence

/-!
# Faces of the models: general facts

For an allowed model `St n d` (positive Hermitian matrices of trace one):

* the zero set in `St n d` of a linear functional that is nonnegative on `St n d` is a face
  (`isFaceOf_zeroSet`); in particular `lineSet n d R = {A ∈ St n d | ⟨A, R⟩ = 0}` is a face;
  each trace-one idempotent is a point face;
* a face containing a state all of whose spectral coefficients are positive is all of
  `St n d` (`face_eq_st_of_pos`), and a face containing a state contains every trace-one
  idempotent of its spectral decomposition with positive coefficient (`mem_face_of_coeff`);
* every trace-one idempotent belongs to a Jordan frame, and is the image of any chosen diagonal
  matrix unit under a Jordan automorphism (`exists_aut_to`).

Reference: the paper's Lemma 2.7 and the description of the faces of `St_n(D)` after
Definition 2.6; J. Faraut and A. Korányi, *Analysis on symmetric cones*, Oxford 1994,
Theorem IV.2.5 (transitivity on frames).
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.ModelFaces

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Spectral
  ProjectiveFaces.Minors ProjectiveFaces.Incidence

set_option linter.unusedSectionVars false

variable {n d : ℕ}

/-- The states orthogonal to `R`: for a trace-one idempotent `R` of `Herm 3 d` this is the line
face of the model opposite to the point `R`. -/
def lineSet (n d : ℕ) (R : Mat n) : Set (Mat n) := {A | A ∈ St n d ∧ hinner A R = 0}

theorem hinner_add_left' (A B C : Mat n) : hinner (A + B) C = hinner A C + hinner B C := by
  rw [← hinnerBil_apply, map_add, LinearMap.add_apply, hinnerBil_apply, hinnerBil_apply]

/-- The zero set in `St n d` of a pairing nonnegative on `St n d` is a face. -/
theorem isFaceOf_zeroSet (h : Allowed n d) {Y : Mat n} (hY : ∀ A ∈ St n d, 0 ≤ hinner A Y) :
    IsFaceOf (St n d) {A | A ∈ St n d ∧ hinner A Y = 0} := by
  have pkg := allowedPackage h
  refine ⟨fun A hA B hB a b ha hb hab => ⟨pkg.convex_st hA.1 hB.1 ha hb hab, ?_⟩,
    ⟨fun A hA => hA.1, fun x₁ h₁ x₂ h₂ x hx hseg => ?_⟩⟩
  · rw [hinner_add_left', hinner_smul_left, hinner_smul_left, hA.2, hB.2]; ring
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
    have e := hx.2
    rw [hinner_add_left', hinner_smul_left, hinner_smul_left] at e
    have e1 := hY _ h₁; have e2 := hY _ h₂
    exact ⟨h₁, by nlinarith [mul_nonneg ha.le e1, mul_nonneg hb.le e2]⟩

theorem hinner_nonneg_st (h : Allowed n d) {R A : Mat n} (hR : R ∈ Idem n d)
    (hA : A ∈ St n d) : 0 ≤ hinner A R :=
  (allowedPackage h).pair_nonneg A hA.1 R hR

theorem isFaceOf_lineSet (h : Allowed n d) {R : Mat n} (hR : R ∈ Idem n d) :
    IsFaceOf (St n d) (lineSet n d R) :=
  isFaceOf_zeroSet h fun _ hA => hinner_nonneg_st h hR hA

theorem isFaceOf_point (h : Allowed n d) {P : Mat n} (hP : P ∈ Idem n d) :
    IsFaceOf (St n d) {P} := by
  refine ⟨convex_singleton P, isExtreme_singleton.2 ?_⟩
  rw [(idempotentExtreme h hP).2.2.2]; exact hP

/-! ### Frames -/

theorem frame_perm {F : Fin n → Mat n} (hF : IsFrame n d F) (σ : Equiv.Perm (Fin n)) :
    IsFrame n d (F ∘ σ) :=
  ⟨fun i => hF.1 _, fun i j hij => hF.2.1 _ _ (σ.injective.ne hij), by
    rw [← hF.2.2]; exact Equiv.sum_comp σ F⟩

theorem frame_sum_eq_hone {F : Fin n → Mat n} (hF : IsFrame n d F) : ∑ i, F i = hone n := hF.2.2

/-- Every trace-one idempotent belongs to a Jordan frame. -/
theorem exists_frame_of_idem (h : Allowed n d) {P : Mat n} (hP : P ∈ Idem n d) :
    ∃ F : Fin n → Mat n, IsFrame n d F ∧ ∃ i, F i = P := by
  have pkg := allowedPackage h
  obtain ⟨t, F, hF, hPF⟩ := pkg.spectral P hP.1
  have htF : ∀ i, hinner (F i) P = t i := fun i => by
    rw [hinner_comm, hPF, hF.hinner_sum_eq]
  have ht0 : ∀ i, 0 ≤ t i := fun i => by
    rw [← htF i]; exact pkg.hinner_nonneg (pkg.idem_mem (hF.1 i)) (pkg.idem_mem hP)
  have hs1 : ∑ i, t i = 1 := by rw [← hF.htr_sum_eq, ← hPF]; exact hP.2.2
  have hsq : ∑ i, t i * t i = 1 := by
    rw [← hinner_idem_self hP]
    calc ∑ i, t i * t i = hinner (∑ i, t i • F i) P := by
          rw [hinner_sum_left]; simp_rw [htF]
      _ = hinner P P := by rw [← hPF]
  have hle : ∀ i, t i ≤ 1 := fun i =>
    hs1 ▸ Finset.single_le_sum (fun j _ => ht0 j) (Finset.mem_univ i)
  have hz : ∑ i, t i * (1 - t i) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hs1, hsq, sub_self]
  have hzi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (ht0 i) (sub_nonneg.2 (hle i))).1 hz
  obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
    by_contra hc; push Not at hc
    have : ∑ i, t i = 0 := Finset.sum_eq_zero fun i _ => hc i
    linarith
  have h1 : t i = 1 := by
    have := hzi i (Finset.mem_univ i)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hi
    · linarith
  refine ⟨F, hF, i, (pkg.eq_of_hinner_eq_one (hF.1 i) (pkg.idem_subset_st hP) ?_).symm⟩
  rw [htF, h1]

/-- Every trace-one idempotent is the image of the diagonal unit `E_{i₀ i₀}` under a Jordan
automorphism (which preserves pairing, trace-one idempotents, cone and section). -/
theorem exists_aut_to (h : Allowed n d) {P : Mat n} (hP : P ∈ Idem n d) (i₀ : Fin n) :
    ∃ g : hermSub n d ≃ₗ[ℝ] hermSub n d, IsJordanAut g ∧
      ∀ A : hermSub n d, (A : Mat n) = diagUnit n i₀ → (g A : Mat n) = P := by
  obtain ⟨F, hF, i, hi⟩ := exists_frame_of_idem h hP
  obtain ⟨g, hg, hgF, -⟩ :=
    jordanAutomorphism h (diagFrame (one_le_of_allowed h)) (frame_perm hF (Equiv.swap i₀ i))
  refine ⟨g, hg, fun A hA => ?_⟩
  rw [hgF i₀ A hA]; simp [hi]

/-! ### Faces through states -/

theorem hone_sub_mem_posCone (h : Allowed n d) {B : Mat n} (hB : B ∈ St n d) :
    hone n - B ∈ PosCone n d := by
  have pkg := allowedPackage h
  obtain ⟨s, G, hG, hBG, hs⟩ := pkg.spectral_pos hB.1
  have hs1 : ∑ i, s i = 1 := by rw [← hG.htr_sum_eq, ← hBG]; exact hB.2
  have : hone n - B = ∑ i, (1 - s i) • G i := by
    rw [hBG, ← hG.2.2]
    simp only [sub_smul, one_smul, Finset.sum_sub_distrib]
  rw [this]
  exact pkg.sum_mem _ _ _ (fun i _ => sub_nonneg.2
    (hs1 ▸ Finset.single_le_sum (fun j _ => hs j) (Finset.mem_univ i))) fun i _ => hG.1 i

/-- A face containing a state whose spectral coefficients are all positive is the whole
section. -/
theorem face_eq_st_of_pos (h : Allowed n d) {F : Set (Mat n)} (hF : IsFaceOf (St n d) F)
    {A : Mat n} (hA : A ∈ F) {t : Fin n → ℝ} {Q : Fin n → Mat n} (hQ : IsFrame n d Q)
    (hAQ : A = ∑ i, t i • Q i) (ht : ∀ i, 0 < t i) : F = St n d := by
  have pkg := allowedPackage h
  have hAst : A ∈ St n d := hF.2.1 hA
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, pos_of_allowed h⟩, Finset.mem_univ _⟩
  set m := Finset.univ.inf' hne t / 2 with hm
  have hmt : ∀ i, m ≤ t i / 2 := fun i => by
    rw [hm]; exact div_le_div_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) two_pos.le
  have hm0 : 0 < m := by
    rw [hm]; obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' hne t; rw [hi]; linarith [ht i]
  have hs1 : ∑ i, t i = 1 := by rw [← hQ.htr_sum_eq, ← hAQ]; exact hAst.2
  have hti1 : ∀ i, t i ≤ 1 := fun i =>
    hs1 ▸ Finset.single_le_sum (fun j _ => (ht j).le) (Finset.mem_univ i)
  have hm1 : m < 1 := by
    have := hmt ⟨0, pos_of_allowed h⟩; have := hti1 ⟨0, pos_of_allowed h⟩; linarith
  refine le_antisymm hF.2.1 fun B hB => ?_
  have hpos : A - m • B ∈ PosCone n d := by
    have : A - m • B = (∑ i, (t i - m) • Q i) + m • (hone n - B) := by
      rw [hAQ, ← hQ.2.2]
      simp only [sub_smul, Finset.sum_sub_distrib, smul_sub, Finset.smul_sum]
      abel
    rw [this]
    exact pkg.add_mem _ (pkg.sum_mem _ _ _ (fun i _ => by linarith [hmt i, ht i])
      fun i _ => hQ.1 i) _ (pkg.smul_mem _ hm0.le _ (hone_sub_mem_posCone h hB))
  set C := (1 - m)⁻¹ • (A - m • B) with hC
  have hm1' : (1 - m) ≠ 0 := by linarith
  have hCst : C ∈ St n d := by
    refine ⟨pkg.smul_mem _ (inv_nonneg.2 (by linarith)) _ hpos, ?_⟩
    rw [hC, htr_smul, ← htrL_apply, map_sub, map_smul, htrL_apply, htrL_apply, hAst.2, hB.2,
      smul_eq_mul, mul_one, inv_mul_cancel₀ hm1']
  have hAeq : m • B + (1 - m) • C = A := by
    rw [hC, smul_smul, mul_inv_cancel₀ hm1', one_smul]; abel
  exact hF.2.2 hB hCst hA ⟨m, 1 - m, hm0, by linarith, by ring, hAeq⟩

/-- A face containing a state contains each trace-one idempotent of its spectral decomposition
that has a positive coefficient. -/
theorem mem_face_of_coeff (h : Allowed n d) {F : Set (Mat n)} (hF : IsFaceOf (St n d) F)
    {A : Mat n} (hA : A ∈ F) {t : Fin n → ℝ} {Q : Fin n → Mat n} (hQ : IsFrame n d Q)
    (hAQ : A = ∑ i, t i • Q i) (ht : ∀ i, 0 ≤ t i) {i : Fin n} (hti : 0 < t i) : Q i ∈ F := by
  have pkg := allowedPackage h
  have hAst : A ∈ St n d := hF.2.1 hA
  have hs1 : ∑ i, t i = 1 := by rw [← hQ.htr_sum_eq, ← hAQ]; exact hAst.2
  have hti1 : t i ≤ 1 := hs1 ▸ Finset.single_le_sum (fun j _ => ht j) (Finset.mem_univ i)
  rcases eq_or_lt_of_le hti1 with h1 | h1
  · have : hinner (Q i) A = 1 := by rw [hinner_comm, hAQ, hQ.hinner_sum_eq, h1]
    rw [← pkg.eq_of_hinner_eq_one (hQ.1 i) hAst this]; exact hA
  have hX : A - t i • Q i = ∑ j, Function.update t i 0 j • Q j := by
    rw [hAQ, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self, zero_smul, zero_add, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hpos : A - t i • Q i ∈ PosCone n d := by
    rw [hX]
    exact pkg.sum_mem _ _ _ (fun j _ => by
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj]; exact ht j) fun j _ => hQ.1 j
  have hne : (1 - t i) ≠ 0 := by linarith
  set C := (1 - t i)⁻¹ • (A - t i • Q i) with hC
  have hCst : C ∈ St n d := by
    refine ⟨pkg.smul_mem _ (inv_nonneg.2 (by linarith)) _ hpos, ?_⟩
    rw [hC, htr_smul, ← htrL_apply, map_sub, map_smul, htrL_apply, htrL_apply, hAst.2,
      (hQ.1 i).2.2, smul_eq_mul, mul_one, inv_mul_cancel₀ hne]
  have hAeq : t i • Q i + (1 - t i) • C = A := by
    rw [hC, smul_smul, mul_inv_cancel₀ hne, one_smul]; abel
  exact hF.2.2 (pkg.idem_subset_st (hQ.1 i)) hCst hA ⟨t i, 1 - t i, hti, by linarith, by ring,
    hAeq⟩

end ProjectiveFaces.ModelFaces
