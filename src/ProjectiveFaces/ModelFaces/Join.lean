module

public import ProjectiveFaces.ModelFaces.Basic

/-!
# Order three: the point orthogonal to two points

In `Herm 3 d` (any allowed `d`, including `𝕆`), two distinct trace-one idempotents `P ≠ Q` have
exactly one trace-one idempotent `R` orthogonal to both. After a Jordan automorphism `P = E₀₀`;
then `R = (I - E₀₀) - S`, where `S` is the normalization of the lower `2 × 2` corner of `Q`, which
again satisfies the minor identities. Uniqueness: an idempotent orthogonal to `E₀₀` has zero first
row and column, so it pairs with `S` only through the corner.

Also: `I - R - Y` is a trace-one idempotent when `R, Y` are orthogonal trace-one idempotents, and
every trace-one idempotent `R` is orthogonal to three distinct trace-one idempotents.

Reference: the paper's Lemma 2.7 and the description of the faces of `St_3(D)` (the points and
lines of the projective plane over `D`) after Definition 2.6; J. C. Baez, *The octonions*, §3.4.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.ModelFaces

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Spectral
  ProjectiveFaces.Minors ProjectiveFaces.Incidence

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-! ### Matrices with zero first row and column -/

/-- `X` has zero first row and first column. -/
def RowZero (X : Mat 3) : Prop := ∀ b, X 0 b = 0 ∧ X b 0 = 0

/-- The matrix `Q` with its first row and column replaced by zero. -/
def cut0 (Q : Mat 3) : Mat 3 := fun a b => if a = 0 ∨ b = 0 then 0 else Q a b

/-- `I - E₀₀`. -/
def eRest : Mat 3 := hone 3 - diagUnit 3 0

theorem csq_zero' : csq (0 : Coef) = 0 := by simp [csq, cip_eq]

theorem rowZero_cut0 (Q : Mat 3) : RowZero (cut0 Q) := fun b => by simp [cut0]

theorem rowZero_eRest : RowZero eRest := fun b => by
  fin_cases b <;> simp [eRest, hone, diagUnit]

theorem rowZero_sub {X Y : Mat 3} (hX : RowZero X) (hY : RowZero Y) : RowZero (X - Y) :=
  fun b => by simp [Matrix.sub_apply, (hX b).1, (hX b).2, (hY b).1, (hY b).2]

theorem rowZero_smul {X : Mat 3} (hX : RowZero X) (t : ℝ) : RowZero (t • X) :=
  fun b => by simp [Matrix.smul_apply, (hX b).1, (hX b).2]

theorem cut0_herm {Q : Mat 3} (hQ : Q ∈ Herm 3 d) : cut0 Q ∈ Herm 3 d := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · unfold cut0; split_ifs
    · exact (coefSub d).zero_mem
    · exact hQ.1 a b
  · unfold cut0
    by_cases h : a = 0 ∨ b = 0
    · rw [ite_eq_left h, ite_eq_left h.symm, cconj_zero]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]; exact hQ.2 a b

theorem cut0_minors {Q : Mat 3} (hQ : MinorEqs Q) : MinorEqs (cut0 Q) := by
  refine ⟨fun a b => ?_, fun a b k => ?_⟩
  · unfold cut0
    by_cases ha : a = 0
    · simp [ha, csq_zero']
    by_cases hb : b = 0
    · simp [hb, csq_zero']
    simp only [ha, hb, or_self, ite_false]; exact hQ.1 a b
  · unfold cut0
    by_cases ha : a = 0
    · simp [ha, cmul_zero_left]
    by_cases hb : b = 0
    · simp [hb, cmul_zero_right]
    by_cases hk : k = 0
    · simp [hk, cmul_zero_left]
    simp only [ha, hb, hk, or_self, ite_false]; exact hQ.2 a b k

theorem mmul_eRest_left {X : Mat 3} (hX : RowZero X) : mmul eRest X = X := by
  funext a b
  simp only [mmul, Fin.sum_univ_three, eRest, Matrix.sub_apply, hone, diagUnit]
  fin_cases a <;> simp [(hX b).1, cmul_zero_left, cmul_one_left]

theorem mmul_eRest_right {X : Mat 3} (hX : RowZero X) : mmul X eRest = X := by
  funext a b
  simp only [mmul, Fin.sum_univ_three, eRest, Matrix.sub_apply, hone, diagUnit]
  fin_cases b <;> simp [(hX a).2, cmul_zero_right, cmul_one_right]

theorem jprod_eRest {X : Mat 3} (hX : RowZero X) : jprod eRest X = X := by
  rw [jprod, mmul_eRest_left hX, mmul_eRest_right hX, ← two_smul ℝ X, smul_smul]; norm_num

theorem htr_hone3 : htr (hone 3) = 3 := by
  simp [htr, hone]

theorem htr_diagUnit (n : ℕ) (i : Fin n) : htr (diagUnit n i) = 1 := by
  simp only [htr, diagUnit, and_self]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]; simp

theorem htr_sub (A B : Mat 3) : htr (A - B) = htr A - htr B := by
  rw [← htrL_apply, map_sub, htrL_apply, htrL_apply]

theorem htr_eRest : htr eRest = 2 := by
  rw [eRest, htr_sub, htr_hone3, htr_diagUnit]; norm_num

theorem hinner_diagUnit {n : ℕ} (X : Mat n) (i : Fin n) : hinner X (diagUnit n i) = (X i i).1.re := by
  rw [hinner_eq]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp [diagUnit, cip_eq]
    · intro j _ hj; simp [diagUnit, Ne.symm hj, cip_eq, hj]
    · simp
  · intro j _ hj
    exact Finset.sum_eq_zero fun k _ => by simp [diagUnit, hj, cip_eq]
  · simp

theorem hinner_eRest {S : Mat 3} (hS : RowZero S) : hinner eRest S = htr S := by
  rw [eRest, hinner_sub_left, hinner_hone, hinner_comm, hinner_diagUnit, (hS 0).1]; simp

theorem hinner_cut0 {X : Mat 3} (hX : RowZero X) (Q : Mat 3) : hinner X Q = hinner X (cut0 Q) := by
  rw [hinner_eq, hinner_eq]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  unfold cut0
  by_cases ha : a = 0
  · subst ha; simp [(hX b).1, cip_eq]
  by_cases hb : b = 0
  · subst hb; simp [(hX a).2, cip_eq]
  simp [ha, hb]

theorem rowZero_of_idem (h : Allowed 3 d) {R : Mat 3} (hR : R ∈ Idem 3 d)
    (h0 : hinner R (diagUnit 3 0) = 0) : RowZero R := by
  have hm := minors_of_idem h hR
  rw [hinner_diagUnit] at h0
  have hrow : ∀ b, R 0 b = 0 := fun b => by
    have := hm.1 0 b
    rw [h0, zero_mul] at this
    exact csq_eq_zero_iff.1 this.symm
  exact fun b => ⟨hrow b, by rw [hR.1.2 0 b, hrow b, cconj_zero]⟩

theorem hone_herm (h : Allowed n d) : hone n ∈ Herm n d := by
  rw [← (diagFrame (n := n) (one_le_of_allowed h)).2.2]
  exact (hermSub n d).sum_mem fun i _ => ((diagFrame (one_le_of_allowed h)).1 i).1

/-! ### The diagonal case -/

theorem cut0_ne_zero (h : Allowed 3 d) {Q : Mat 3} (hQ : Q ∈ Idem 3 d)
    (hne : Q ≠ diagUnit 3 0) : cut0 Q ≠ 0 := by
  intro h0
  have hz : ∀ a b, a ≠ 0 → b ≠ 0 → Q a b = 0 := fun a b ha hb => by
    have := congrFun (congrFun h0 a) b
    simpa [cut0, ha, hb] using this
  have hm := minors_of_idem h hQ
  have hH := hQ.1
  have h11 : (Q 1 1).1.re = 0 := by rw [hz 1 1 (by decide) (by decide)]; simp
  have h22 : (Q 2 2).1.re = 0 := by rw [hz 2 2 (by decide) (by decide)]; simp
  have h00 : (Q 0 0).1.re = 1 := by
    have := hQ.2.2; simp only [htr, Fin.sum_univ_three] at this; linarith
  have hr : ∀ b, b ≠ 0 → Q 0 b = 0 := fun b hb => by
    have := hm.1 0 b
    have hbb : (Q b b).1.re = 0 := by rw [hz b b hb hb]; simp
    rw [hbb, mul_zero] at this
    exact csq_eq_zero_iff.1 this.symm
  apply hne
  funext a b
  have hd0 := herm_diag hH 0
  rw [h00, one_smul] at hd0
  fin_cases a <;> fin_cases b <;>
    simp [diagUnit, hd0, hr 1 (by decide), hr 2 (by decide), hz 1 1 (by decide) (by decide),
      hz 1 2 (by decide) (by decide), hz 2 1 (by decide) (by decide),
      hz 2 2 (by decide) (by decide), hH.2 0 1, hH.2 0 2, cconj_zero]

/-- The point orthogonal to `E₀₀` and a second trace-one idempotent. -/
theorem join_diag (h : Allowed 3 d) {Q : Mat 3} (hQ : Q ∈ Idem 3 d) (hne : Q ≠ diagUnit 3 0) :
    ∃ R ∈ Idem 3 d, hinner R (diagUnit 3 0) = 0 ∧ hinner R Q = 0 ∧
      ∀ R' ∈ Idem 3 d, hinner R' (diagUnit 3 0) = 0 → hinner R' Q = 0 → R' = R := by
  have pkg := allowedPackage h
  set C := cut0 Q with hCdef
  have hC0 : C ≠ 0 := cut0_ne_zero h hQ hne
  have hCm : MinorEqs C := cut0_minors (minors_of_idem h hQ)
  have hCH : C ∈ Herm 3 d := cut0_herm hQ.1
  have htC : htr C ≠ 0 := htr_ne_zero_of_minors hCm hC0
  set S := (htr C)⁻¹ • C with hSdef
  have hS : S ∈ Idem 3 d := idem_of_minors hCH hCm hC0
  have hSz : RowZero S := rowZero_smul (rowZero_cut0 Q) _
  have hCS : C = htr C • S := by rw [hSdef, smul_smul, mul_inv_cancel₀ htC, one_smul]
  set R := eRest - S with hRdef
  have hRz : RowZero R := rowZero_sub rowZero_eRest hSz
  have hEH : eRest ∈ Herm 3 d :=
    (hermSub 3 d).sub_mem (hone_herm h) ((diagFrame (one_le_of_allowed h)).1 0).1
  have hR : R ∈ Idem 3 d := by
    refine ⟨(hermSub 3 d).sub_mem hEH hS.1, ?_, ?_⟩
    · have hSE : jprod S eRest = S := by rw [jprod_comm]; exact jprod_eRest hSz
      simp only [hRdef, ← jprodL_apply, map_sub, LinearMap.sub_apply]
      simp only [jprodL_apply, jprod_eRest rowZero_eRest, jprod_eRest hSz, hSE, hS.2.1]
      abel
    · rw [hRdef, htr_sub, htr_eRest, hS.2.2]; norm_num
  have hRS : hinner R S = 0 := by
    rw [hRdef, hinner_sub_left, hinner_eRest hSz, hS.2.2, hinner_idem_self hS, sub_self]
  refine ⟨R, hR, ?_, ?_, fun R' hR' h1 h2 => ?_⟩
  · rw [hinner_diagUnit, (hRz 0).1]; simp
  · rw [hinner_cut0 hRz, ← hCdef, hCS, hinner_smul_right, hRS, mul_zero]
  · have hR'z := rowZero_of_idem h hR' h1
    rw [hinner_cut0 hR'z, ← hCdef, hCS, hinner_smul_right] at h2
    have hR'S : hinner R' S = 0 := (mul_eq_zero.1 h2).resolve_left htC
    have : hinner R R' = 1 := by
      rw [hRdef, hinner_sub_left, hinner_eRest hR'z, hR'.2.2, hinner_comm, hR'S, sub_zero]
    exact pkg.eq_of_hinner_eq_one hR (pkg.idem_subset_st hR') this

/-! ### Transport by Jordan automorphisms -/

/-- **Join of two points** (order three): two distinct trace-one idempotents have exactly one
trace-one idempotent orthogonal to both. -/
theorem join (h : Allowed 3 d) {P Q : Mat 3} (hP : P ∈ Idem 3 d) (hQ : Q ∈ Idem 3 d)
    (hPQ : P ≠ Q) :
    ∃ R ∈ Idem 3 d, hinner R P = 0 ∧ hinner R Q = 0 ∧
      ∀ R' ∈ Idem 3 d, hinner R' P = 0 → hinner R' Q = 0 → R' = R := by
  have pkg := allowedPackage h
  obtain ⟨g, hg, hgP⟩ := exists_aut_to h hP 0
  have hE : diagUnit 3 0 ∈ Herm 3 d := ((diagFrame (one_le_of_allowed h)).1 0).1
  set E : hermSub 3 d := ⟨diagUnit 3 0, hE⟩
  have hgE : (g E : Mat 3) = P := hgP E rfl
  set Q₀ := g.symm ⟨Q, hQ.1⟩
  have hgQ : (g Q₀ : Mat 3) = Q := by simp [Q₀]
  have hQ₀ : (Q₀ : Mat 3) ∈ Idem 3 d := (hg.mem_idem_iff pkg Q₀).1 (hgQ ▸ hQ)
  have hQ₀ne : (Q₀ : Mat 3) ≠ diagUnit 3 0 := by
    intro e
    have : Q₀ = E := Subtype.ext e
    apply hPQ; rw [← hgE, ← hgQ, this]
  obtain ⟨R₀, hR₀, h1, h2, huniq⟩ := join_diag h hQ₀ hQ₀ne
  set R₀' : hermSub 3 d := ⟨R₀, hR₀.1⟩
  refine ⟨g R₀', (hg.mem_idem_iff pkg R₀').2 hR₀, ?_, ?_, fun R' hR' e1 e2 => ?_⟩
  · rw [← hgE, hg.hinner_eq pkg]; exact h1
  · rw [← hgQ, hg.hinner_eq pkg]; exact h2
  · set R'₀ := g.symm ⟨R', hR'.1⟩
    have hgR' : (g R'₀ : Mat 3) = R' := by simp [R'₀]
    have hR'₀ : (R'₀ : Mat 3) ∈ Idem 3 d := (hg.mem_idem_iff pkg R'₀).1 (hgR' ▸ hR')
    have f1 : hinner (R'₀ : Mat 3) (diagUnit 3 0) = 0 := by
      rw [← hg.hinner_eq pkg R'₀ E, hgR', hgE]; exact e1
    have f2 : hinner (R'₀ : Mat 3) Q₀ = 0 := by
      rw [← hg.hinner_eq pkg R'₀ Q₀, hgR', hgQ]; exact e2
    have := huniq _ hR'₀ f1 f2
    have : R'₀ = R₀' := Subtype.ext this
    rw [← hgR', this]

/-- If `R, Y` are orthogonal trace-one idempotents of `Herm 3 d`, then `I - R - Y` is one too. -/
theorem compl_idem (h : Allowed 3 d) {R Y : Mat 3} (hR : R ∈ Idem 3 d) (hY : Y ∈ Idem 3 d)
    (hRY : hinner Y R = 0) : hone 3 - R - Y ∈ Idem 3 d := by
  have pkg := allowedPackage h
  have hj : jprod Y R = 0 := pkg.jprod_eq_zero (pkg.idem_mem hY) (pkg.idem_mem hR) hRY
  have hone_j : ∀ X : Mat 3, jprod (hone 3) X = X := fun X => by
    have h1 : mmul (hone 3) X = X := by
      funext a b; simp only [mmul, hone]
      rw [Finset.sum_eq_single a]
      · simp [cmul_one_left]
      · intro k _ hk; simp [Ne.symm hk, cmul_zero_left]
      · simp
    have h2 : mmul X (hone 3) = X := by
      funext a b; simp only [mmul, hone]
      rw [Finset.sum_eq_single b]
      · simp [cmul_one_right]
      · intro k _ hk; simp [hk, cmul_zero_right]
      · simp
    rw [jprod, h1, h2, ← two_smul ℝ X, smul_smul]; norm_num
  refine ⟨(hermSub 3 d).sub_mem ((hermSub 3 d).sub_mem (hone_herm h) hR.1) hY.1, ?_, ?_⟩
  · have hRY' : jprod R Y = 0 := by rw [jprod_comm]; exact hj
    have hR1 : jprod R (hone 3) = R := by rw [jprod_comm]; exact hone_j R
    have hY1 : jprod Y (hone 3) = Y := by rw [jprod_comm]; exact hone_j Y
    simp only [← jprodL_apply, map_sub, LinearMap.sub_apply]
    simp only [jprodL_apply, hone_j, hR1, hY1, hj, hRY', hR.2.1, hY.2.1]
    abel
  · rw [htr_sub, htr_sub, htr_hone3, hR.2.2, hY.2.2]; norm_num

/-- Every trace-one idempotent of `Herm 3 d` is orthogonal to three distinct trace-one
idempotents. -/
theorem three_points (h : Allowed 3 d) {R : Mat 3} (hR : R ∈ Idem 3 d) :
    ∃ a ∈ Idem 3 d, ∃ b ∈ Idem 3 d, ∃ c ∈ Idem 3 d, hinner a R = 0 ∧ hinner b R = 0 ∧
      hinner c R = 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have pkg := allowedPackage h
  have hd1 := one_le_of_allowed h
  obtain ⟨g, hg, hgR⟩ := exists_aut_to h hR 0
  have hfr := diagFrame (n := 3) (d := d) hd1
  set ξ : Fin 3 → Coef := ![0, cone, cone]
  have hξ : ∀ i, ξ i ∈ coef d := fun i => by
    have hc : cone ∈ coef d := by
      have := smul_cone_mem_coef (d := d) hd1 1; rwa [one_smul] at this
    fin_cases i
    · exact (coefSub d).zero_mem
    · exact hc
    · exact hc
  set X := (htr (dyad ξ))⁻¹ • dyad ξ
  have hX : X ∈ Idem 3 d := (pivotDyad h X).2 ⟨ξ, 1, hξ, rfl, rfl⟩
  have hX0 : hinner X (diagUnit 3 0) = 0 := by
    rw [hinner_diagUnit]; simp [X, dyad, ξ, cmul_zero_left]
  have hX12 : X 1 2 ≠ 0 := by
    have ht : htr (dyad ξ) = 2 := by
      rw [htr_dyad]; simp [ξ, Fin.sum_univ_three, csq_cone, csq_zero']; norm_num
    simp only [X, Matrix.smul_apply, ht, dyad, ξ]
    simp [cconj_one, cmul_one_left]
  have hE1 := hfr.1 1; have hE2 := hfr.1 2; have hE0 := hfr.1 0
  have himg : ∀ M (hM : M ∈ Idem 3 d), hinner M (diagUnit 3 0) = 0 →
      (g ⟨M, hM.1⟩ : Mat 3) ∈ Idem 3 d ∧ hinner (g ⟨M, hM.1⟩ : Mat 3) R = 0 := fun M hM h0 => by
    refine ⟨(hg.mem_idem_iff pkg _).2 hM, ?_⟩
    rw [← hgR ⟨diagUnit 3 0, hE0.1⟩ rfl, hg.hinner_eq pkg]
    exact h0
  have hinj : ∀ M M' (hM : M ∈ Herm 3 d) (hM' : M' ∈ Herm 3 d),
      (g ⟨M, hM⟩ : Mat 3) = g ⟨M', hM'⟩ → M = M' := fun M M' hM hM' e => by
    have := g.injective (Subtype.ext e)
    exact congrArg Subtype.val this
  have h10 : hinner (diagUnit 3 1) (diagUnit 3 0) = 0 := by
    rw [hinner_diagUnit]; simp [diagUnit]
  have h20 : hinner (diagUnit 3 2) (diagUnit 3 0) = 0 := by
    rw [hinner_diagUnit]; simp [diagUnit]
  obtain ⟨ia, ha⟩ := himg _ hE1 h10
  obtain ⟨ib, hb⟩ := himg _ hE2 h20
  obtain ⟨ic, hc⟩ := himg _ hX hX0
  refine ⟨_, ia, _, ib, _, ic, ha, hb, hc, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := congrFun (congrFun (hinj _ _ hE1.1 hE2.1 e) 1) 1
    simp [diagUnit] at this
  · have := congrFun (congrFun (hinj _ _ hE1.1 hX.1 e) 1) 2
    exact hX12 (by rw [← this]; simp [diagUnit])
  · have := congrFun (congrFun (hinj _ _ hE2.1 hX.1 e) 1) 2
    exact hX12 (by rw [← this]; simp [diagUnit])

end ProjectiveFaces.ModelFaces
