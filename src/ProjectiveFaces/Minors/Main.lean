module

public import ProjectiveFaces.Minors.Idem

/-!
# Rank-one elements, pivot dyads, exposure and closedness (Lemma 2.7(ii))

For every allowed model `(n, d)` (`d = 1, 2, 4` with `n ≥ 1`, or `n = 3`, `d = 8`):

* `minorIff`: a nonzero `x ∈ Herm n d` is a real multiple of a trace-one idempotent iff it
  satisfies the minor identities `x_{ii} x_{jj} = |x_{ij}|²`, `x_{kk} x_{ij} = x_{ik} x_{kj}`
  (`minorIff_all` includes `x = 0`; `minorIff_cone` is the version inside the positive cone, where
  the multiple is nonnegative);
* `pivotDyad`: the trace-one idempotents are exactly the normalized dyads `ξξ*/tr(ξξ*)` of
  columns with some entry `ξ_k = 1`;
* `idempotentExtreme`: for a trace-one idempotent `P`, `⟨I - P, Q⟩ = ‖Q - P‖²/2` on trace-one
  idempotents, `⟨I - P, ·⟩ ≥ 0` on the cone with zeros exactly the ray `ℝ_{≥0} P`, and the extreme
  points of `St n d` are the trace-one idempotents;
* `rankConeClosed`: the set `R_n(D)` of real multiples of trace-one idempotents and the cone of
  nonnegative multiples are closed, and the trace-one locus is compact.

Reference: the paper's Lemma 2.7(ii) and its proof.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Minors

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Spectral

set_option linter.unusedSectionVars false

variable {n d : ℕ}

theorem hinner_hone (A : Mat n) : hinner (hone n) A = htr A := by
  rw [hinner_eq]
  simp only [hone, htr]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [cip_eq]
  · intro j _ hj; simp [Ne.symm hj, cip_eq]
  · simp

theorem hinner_smul_right (A B : Mat n) (t : ℝ) : hinner A (t • B) = t * hinner A B := by
  rw [← hinnerBil_apply, map_smul, smul_eq_mul, hinnerBil_apply]

theorem hinner_smul_left (A B : Mat n) (t : ℝ) : hinner (t • A) B = t * hinner A B := by
  rw [← hinnerBil_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hinnerBil_apply]

theorem hinner_sub_left (A B C : Mat n) : hinner (A - B) C = hinner A C - hinner B C := by
  rw [← hinnerBil_apply, map_sub, LinearMap.sub_apply, hinnerBil_apply, hinnerBil_apply]

theorem hinner_sub_right (A B C : Mat n) : hinner C (A - B) = hinner C A - hinner C B := by
  rw [← hinnerBil_apply, map_sub, hinnerBil_apply, hinnerBil_apply]

/-- **Rank-one elements by minors** (Lemma 2.7(ii)): a nonzero Hermitian matrix of an allowed
model is a real multiple of a trace-one idempotent iff it satisfies the minor identities. -/
theorem minorIff (h : Allowed n d) {x : Mat n} (hx : x ∈ Herm n d) (hx0 : x ≠ 0) :
    x ∈ rankOne n d ↔ MinorEqs x := by
  refine ⟨?_, fun hm => mem_rankOne_of_minors hx hm hx0⟩
  rintro ⟨t, P, hP, rfl⟩
  exact minors_smul (minors_of_idem h hP) t

/-- The minor identities describe `R_n(D)` exactly, zero included. -/
theorem minorIff_all (h : Allowed n d) {x : Mat n} (hx : x ∈ Herm n d) :
    x ∈ rankOne n d ↔ MinorEqs x := by
  by_cases hx0 : x = 0
  · subst hx0
    refine ⟨fun _ => minors_zero, fun _ => ⟨0, diagUnit n ⟨0, pos_of_allowed h⟩,
      (diagFrame (one_le_of_allowed h)).1 _, by simp⟩⟩
  · exact minorIff h hx hx0

/-- In the positive cone, the minor identities hold exactly at the nonnegative multiples of
trace-one idempotents. -/
theorem minorIff_cone (h : Allowed n d) {x : Mat n} (hx : x ∈ PosCone n d) :
    MinorEqs x ↔ ∃ t : ℝ, 0 ≤ t ∧ ∃ P ∈ Idem n d, x = t • P := by
  refine ⟨fun hm => ?_, fun ⟨t, ht, P, hP, hxP⟩ => (minorIff_all h hx.1).1 ⟨t, P, hP, hxP⟩⟩
  obtain ⟨t, P, hP, rfl⟩ := (minorIff_all h hx.1).2 hm
  refine ⟨t, ?_, P, hP, rfl⟩
  have := (tracePos h hx).1
  rwa [htr_smul, hP.2.2, mul_one] at this

/-- **Pivot dyads** (Lemma 2.7(ii)): the trace-one idempotents are exactly the matrices
`ξξ*/tr(ξξ*)` for columns `ξ` over `D` with some entry `ξ_k = 1`. -/
theorem pivotDyad (h : Allowed n d) (P : Mat n) :
    P ∈ Idem n d ↔ ∃ (ξ : Fin n → Coef) (k : Fin n), (∀ i, ξ i ∈ coef d) ∧ ξ k = cone ∧
      P = (htr (dyad ξ))⁻¹ • dyad ξ := by
  constructor
  · intro hP
    have hm := minors_of_idem h hP
    have hH := hP.1
    obtain ⟨k, hk⟩ : ∃ k, (P k k).1.re ≠ 0 := by
      by_contra hc; push Not at hc
      have h0 : htr P = 0 := Finset.sum_eq_zero fun k _ => hc k
      rw [hP.2.2] at h0; exact one_ne_zero h0
    set c := (P k k).1.re with hc
    let ξ : Fin n → Coef := fun i => c⁻¹ • P i k
    have hξk : ξ k = cone := by
      simp only [ξ]; rw [herm_diag hH k, ← hc, smul_smul, inv_mul_cancel₀ hk, one_smul]
    have hdy : dyad ξ = c⁻¹ • P := by
      funext i j
      simp only [dyad, ξ, Matrix.smul_apply, cconj_smul, cmul_smul_left, cmul_smul_right]
      rw [← hH.2 j k, ← hm.2 i j k, ← hc, smul_smul, smul_smul]
      congr 1; field_simp
    refine ⟨ξ, k, fun i => (coefSub d).smul_mem _ (hH.1 i k), hξk, ?_⟩
    rw [hdy, htr_smul, hP.2.2, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hk, one_smul]
  · rintro ⟨ξ, k, hξ, hk, rfl⟩
    exact idem_of_minors (dyad_herm (dsub_of_allowed h) hξ) (minors_dyad h hξ hk)
      (dyad_ne_zero hk)

/-- **Exposure of trace-one idempotents** (Lemma 2.7(ii)). For a trace-one idempotent `P`:
`⟨I - P, Q⟩ = ‖Q - P‖²/2` for every trace-one idempotent `Q`; `⟨I - P, ·⟩` is nonnegative on the
positive cone, vanishing there exactly on the ray `ℝ_{≥0} P`; and the extreme points of `St n d`
are exactly the trace-one idempotents. -/
theorem idempotentExtreme (h : Allowed n d) {P : Mat n} (hP : P ∈ Idem n d) :
    (∀ Q ∈ Idem n d, hinner (hone n - P) Q = hinner (Q - P) (Q - P) / 2) ∧
    (∀ A ∈ PosCone n d, 0 ≤ hinner (hone n - P) A) ∧
    (∀ A ∈ PosCone n d, hinner (hone n - P) A = 0 ↔ ∃ t : ℝ, 0 ≤ t ∧ A = t • P) ∧
    Set.extremePoints ℝ (St n d) = Idem n d := by
  have pkg := allowedPackage h
  have hsub : ∀ A, hinner (hone n - P) A = htr A - hinner P A := fun A => by
    rw [hinner_sub_left, hinner_hone]
  have hnorm : ∀ {A : Mat n}, A ∈ PosCone n d → htr A ≠ 0 → (htr A)⁻¹ • A ∈ St n d :=
    fun {A} hA h0 => ⟨pkg.smul_mem _ (inv_nonneg.2 (pkg.htr_nonneg hA)) _ hA, by
      rw [htr_smul, inv_mul_cancel₀ h0]⟩
  refine ⟨fun Q hQ => ?_, fun A hA => ?_, fun A hA => ⟨fun h0 => ?_, ?_⟩,
    pkg.extremePoints_st⟩
  · rw [hsub, hQ.2.2, pkg.one_sub_hinner_idem hP hQ]
    have : P - Q = -(Q - P) := by abel
    rw [this]
    simp only [← hinnerBil_apply, map_neg, LinearMap.neg_apply, neg_neg]
  · rw [hsub]
    by_cases h0 : htr A = 0
    · rw [pkg.eq_zero_of_htr_eq_zero hA h0]; simp [htr_zero, hinner_eq, cip_eq]
    · have hle := pkg.hinner_le_one hP (hnorm hA h0)
      rw [hinner_smul_right] at hle
      have hpos : 0 < htr A := lt_of_le_of_ne (pkg.htr_nonneg hA) (Ne.symm h0)
      rw [inv_mul_le_iff₀ hpos, mul_one] at hle
      linarith
  · rw [hsub] at h0
    by_cases ht : htr A = 0
    · exact ⟨0, le_rfl, by rw [pkg.eq_zero_of_htr_eq_zero hA ht, zero_smul]⟩
    · have h1 : hinner P ((htr A)⁻¹ • A) = 1 := by
        rw [hinner_smul_right, ← sub_eq_zero.1 h0, inv_mul_cancel₀ ht]
      have hB := pkg.eq_of_hinner_eq_one hP (hnorm hA ht) h1
      refine ⟨htr A, pkg.htr_nonneg hA, ?_⟩
      rw [← hB, smul_smul, mul_inv_cancel₀ ht, one_smul]
  · rintro ⟨t, -, rfl⟩
    rw [hsub, htr_smul, hinner_smul_right, hP.2.2, hinner_idem_self hP]; ring

/-! ### Closedness -/

theorem coord_zero (x : Coef) : coord x 0 = x.1.re := by simp [coord]

theorem continuous_re_entry (i j : Fin n) : Continuous fun A : Mat n => (A i j).1.re := by
  have := continuous_coord_entry (n := n) i j 0
  simpa only [coord_zero] using this

theorem continuous_entry (i j : Fin n) : Continuous fun A : Mat n => A i j :=
  (continuous_apply j).comp (continuous_apply i)

theorem continuous_csq_entry (i j : Fin n) : Continuous fun A : Mat n => csq (A i j) := by
  simp only [csq_eq_sum_sq]
  exact continuous_finsetSum _ fun c _ => (continuous_coord_entry i j c).pow 2

theorem continuous_cmul {α : Type*} [TopologicalSpace α] {f g : α → Coef} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => cmul (f x) (g x) := by
  unfold cmul
  fun_prop

theorem isClosed_minorEqs : IsClosed {x : Mat n | MinorEqs x} := by
  have : {x : Mat n | MinorEqs x} =
      (⋂ i, ⋂ j, {x : Mat n | (x i i).1.re * (x j j).1.re = csq (x i j)}) ∩
      ⋂ i, ⋂ j, ⋂ k, {x : Mat n | (x k k).1.re • x i j = cmul (x i k) (x k j)} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact Iff.rfl
  rw [this]
  refine (isClosed_iInter fun i => isClosed_iInter fun j => ?_).inter
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k => ?_)
  · exact isClosed_eq ((continuous_re_entry i i).mul (continuous_re_entry j j))
      (continuous_csq_entry i j)
  · have h1 : Continuous fun x : Mat n => (x k k).1.re • x i j :=
      (continuous_re_entry k k).smul (continuous_entry i j)
    have h2 : Continuous fun x : Mat n => cmul (x i k) (x k j) :=
      continuous_cmul (continuous_entry i k) (continuous_entry k j)
    exact isClosed_eq h1 h2

theorem rankOne_eq (h : Allowed n d) : rankOne n d = Herm n d ∩ {x | MinorEqs x} := by
  ext x
  refine ⟨fun hx => ?_, fun ⟨hx, hm⟩ => (minorIff_all h hx).2 hm⟩
  obtain ⟨t, P, hP, rfl⟩ := hx
  exact ⟨(hermSub n d).smul_mem t hP.1, minors_smul (minors_of_idem h hP) t⟩

theorem nonnegRankOne_eq (h : Allowed n d) :
    {x : Mat n | ∃ t : ℝ, 0 ≤ t ∧ ∃ P ∈ Idem n d, x = t • P} = PosCone n d ∩ rankOne n d := by
  have pkg := allowedPackage h
  ext x
  refine ⟨fun ⟨t, ht, P, hP, hx⟩ => ⟨hx ▸ pkg.smul_mem t ht _ (pkg.idem_mem hP), t, P, hP, hx⟩,
    fun ⟨hx, hr⟩ => ?_⟩
  exact (minorIff_cone h hx).1 ((minorIff_all h hx.1).1 hr)

/-- **Closedness** (Lemma 2.7(ii)): `R_n(D)` and the cone of nonnegative multiples of trace-one
idempotents are closed, and the trace-one locus `J_n(D)` is compact. -/
theorem rankConeClosed (h : Allowed n d) :
    IsClosed (rankOne n d) ∧
      IsClosed {x : Mat n | ∃ t : ℝ, 0 ≤ t ∧ ∃ P ∈ Idem n d, x = t • P} ∧
      IsCompact (Idem n d) := by
  have pkg := allowedPackage h
  have h1 : IsClosed (rankOne n d) := by
    rw [rankOne_eq h]; exact isClosed_herm.inter isClosed_minorEqs
  exact ⟨h1, by rw [nonnegRankOne_eq h]; exact pkg.isClosed_posCone.inter h1, pkg.isCompact_idem⟩

end ProjectiveFaces.Minors
