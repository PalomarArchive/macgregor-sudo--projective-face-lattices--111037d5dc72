module

public import ProjectiveFaces.PointwiseExamples.NullityChart

/-!
# Example 8.3: condition (i) fails

`K = St₄(ℝ)`, the real symmetric positive semidefinite `4 × 4` matrices of trace one, in the
affine coordinates `(X₀₁, X₀₂, X₀₃, X₁₁, X₁₂, X₁₃, X₂₂, X₂₃, X₃₃)` of the trace-one hyperplane
(`X₀₀ = 1 − X₁₁ − X₂₂ − X₃₃` there), numbering from `0`, so `K ⊆ ℝ⁹`. Its extreme points are the
`vvᵀ`, `|v| = 1`. At `p = e₀e₀ᵀ` the pencil of Hessians is all of `Sym₃`: conditions (ii) and
(iii) hold, but kernels of dimensions one and two both occur, so (i) fails for every `k`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace ProjectiveFaces.PointwiseExamples

open ProjectiveFacesTargets ProjectiveFaces.Graph ProjectiveFaces.Jet

theorem continuous_rankOneMap : Continuous rankOneMap :=
  continuous_pi fun i => by fin_cases i <;> simp [rankOneMap] <;> fun_prop

theorem nullity_secondDeriv (u v : U 3) :
    secondDeriv nullityChart u v = (2 : ℝ) • nullQ u v :=
  secondDeriv_of_isLittleO
    ((IsGraphAt.contDiffAt nullity_isGraph (by simp [nullΩ, rsq])).of_le two_le_infty)
    nullityChart_zero nullityChart_hasFDerivAt.fderiv nullQ nullQ_symm nullity_littleO u v

/-- The pencil at `p`: `e ↦ [[2e₀, e₁, e₂], [e₁, 2e₃, e₄], [e₂, e₄, 2e₅]]`, `eₖ = e(δₖ)`. -/
theorem nullity_pencil (e : Module.Dual ℝ (U 6)) :
    pencilMat nullityChart e =
      !![2 * e (Pi.single 0 1), e (Pi.single 1 1), e (Pi.single 2 1);
         e (Pi.single 1 1), 2 * e (Pi.single 3 1), e (Pi.single 4 1);
         e (Pi.single 2 1), e (Pi.single 4 1), 2 * e (Pi.single 5 1)] := by
  ext i j
  simp only [pencilMat, nullity_secondDeriv, map_smul, nullQ_apply, smul_eq_mul]
  rw [dual_apply_basis]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ, Pi.single_apply] <;> ring

theorem nullity_range : Set.range (pencilMat nullityChart) = {Q | Q.IsSymm} := by
  ext Q
  constructor
  · rintro ⟨e, rfl⟩
    rw [nullity_pencil]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro hQ
    have h : ∀ i j, Q i j = Q j i := fun i j => (hQ.apply j i)
    refine ⟨dotL ![Q 0 0 / 2, Q 0 1, Q 0 2, Q 1 1 / 2, Q 1 2, Q 2 2 / 2], ?_⟩
    rw [nullity_pencil]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dotL_apply, Fin.sum_univ_succ, Pi.single_apply] <;>
      first | ring | exact h _ _ | (rw [h]; ring)

theorem nullity_condIII : CondIII nullityChart := by
  intro e e' hee
  rw [nullity_pencil, nullity_pencil] at hee
  have hk : ∀ k : Fin 6, e (Pi.single k 1) = e' (Pi.single k 1) := by
    intro k
    fin_cases k
    · have := congrFun (congrFun hee 0) 0; simp at this; exact this
    · have := congrFun (congrFun hee 0) 1; simpa using this
    · have := congrFun (congrFun hee 0) 2; simpa using this
    · have := congrFun (congrFun hee 1) 1; simp at this; exact this
    · have := congrFun (congrFun hee 1) 2; simpa using this
    · have := congrFun (congrFun hee 2) 2; simp at this; exact this
  exact LinearMap.ext fun x => by
    rw [dual_apply_basis e x, dual_apply_basis e' x]
    exact Finset.sum_congr rfl fun k _ => by rw [hk k]

theorem nullity_condII : CondII nullityChart := by
  intro v
  rw [nullity_range]
  by_cases hv : v = 0
  · subst hv
    refine ⟨Matrix.diagonal ![1, 0, 0], Matrix.isSymm_diagonal _, ⟨?_, ?_, ?_⟩, by simp⟩
    · intro h; have := congrFun (congrFun h 0) 0; simp at this
    · rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> simp
    · refine ⟨Pi.single 1 1, by simp, ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
  · obtain ⟨w, hw, hwv⟩ : ∃ w : U 3, w ≠ 0 ∧ ∑ i, w i * v i = 0 := by
      by_cases h01 : v 0 = 0 ∧ v 1 = 0
      · refine ⟨![1, 0, 0], fun h => by simpa using congrFun h 0, ?_⟩
        simp [Fin.sum_univ_three, h01.1]
      · refine ⟨![-(v 1), v 0, 0], fun h => h01 ?_, ?_⟩
        · have h0 := congrFun h 0; have h1 := congrFun h 1
          simp at h0 h1; exact ⟨h1, h0⟩
        · simp [Fin.sum_univ_three]; ring
    refine ⟨Matrix.vecMulVec w w, ?_, ⟨?_, ?_, v, hv, ?_⟩, ?_⟩
    · ext i j; simp [Matrix.vecMulVec, mul_comm]
    · intro h; apply hw; ext i
      have := congrFun (congrFun h i) i
      simpa [Matrix.vecMulVec] using this
    · simpa using Matrix.posSemidef_vecMulVec_self_star w
    all_goals
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec, Matrix.of_apply, Pi.zero_apply]
      rw [show ∑ j, w i * w j * v j = w i * ∑ j, w j * v j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hwv, mul_zero]

theorem finrank_ker_diag_100 :
    Module.finrank ℝ (LinearMap.ker (Matrix.diagonal (![1, 0, 0] : U 3)).mulVecLin) = 2 := by
  have hr : LinearMap.range (Matrix.diagonal (![1, 0, 0] : U 3)).mulVecLin =
      Submodule.span ℝ {Pi.single 0 1} := by
    ext y
    rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨x 0, ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
    · rintro ⟨a, rfl⟩
      refine ⟨a • Pi.single 0 1, ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
  have := LinearMap.finrank_range_add_finrank_ker (Matrix.diagonal (![1, 0, 0] : U 3)).mulVecLin
  rw [hr, finrank_span_single, Module.finrank_fin_fun] at this
  omega

theorem nullity_kernel_two : ∃ Q ∈ Set.range (pencilMat nullityChart), SingularPSD Q ∧
    Module.finrank ℝ (LinearMap.ker Q.mulVecLin) = 2 := by
  refine ⟨Matrix.diagonal ![1, 0, 0], by rw [nullity_range]; exact Matrix.isSymm_diagonal _,
    ⟨?_, ?_, Pi.single 1 1, by simp, ?_⟩, finrank_ker_diag_100⟩
  · intro h; have := congrFun (congrFun h 0) 0; simp at this
  · rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]

theorem nullity_kernel_one : ∃ Q ∈ Set.range (pencilMat nullityChart), SingularPSD Q ∧
    Module.finrank ℝ (LinearMap.ker Q.mulVecLin) = 1 := by
  refine ⟨Matrix.diagonal ![1, 1, 0], by rw [nullity_range]; exact Matrix.isSymm_diagonal _,
    ⟨?_, ?_, Pi.single 2 1, by simp, ?_⟩, ?_⟩
  · intro h; have := congrFun (congrFun h 0) 0; simp at this
  · rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
  · rw [ker_diagonal_single (k := 2) (by simp) fun i hi => by fin_cases i <;> simp at hi ⊢,
      finrank_span_single]

/-- The affine function `1 − (v · w)²` on rank-one points, written in the coordinates. -/
def nullExposeCoef (w : U 4) : U 9 :=
  -![2 * w 0 * w 1, 2 * w 0 * w 2, 2 * w 0 * w 3, w 1 ^ 2 - w 0 ^ 2, 2 * w 1 * w 2,
    2 * w 1 * w 3, w 2 ^ 2 - w 0 ^ 2, 2 * w 2 * w 3, w 3 ^ 2 - w 0 ^ 2]

theorem nullExpose_apply (w v : U 4) :
    (1 - w 0 ^ 2) + dotL (nullExposeCoef w) (rankOneMap v) =
      1 - (∑ i, v i * w i) ^ 2 + w 0 ^ 2 * (∑ i, v i ^ 2 - 1) := by
  simp [dotL_apply, nullExposeCoef, rankOneMap, Fin.sum_univ_succ]; ring

theorem rankOneMap_smul (c : ℝ) (w : U 4) : rankOneMap (c • w) = c ^ 2 • rankOneMap w := by
  funext i; fin_cases i <;> simp [rankOneMap] <;> ring

theorem nullity_extreme : Set.extremePoints ℝ nullityBody = rankOneMap '' unitSphere 4 := by
  have hM : IsCompact (rankOneMap '' unitSphere 4) :=
    (isCompact_unitSphere 4).image continuous_rankOneMap
  refine extremePoints_hull hM fun x hx => ?_
  obtain ⟨w, hw, rfl⟩ := hx
  have hval : ∀ v ∈ unitSphere 4, (1 - w 0 ^ 2) + dotL (nullExposeCoef w) (rankOneMap v) =
      ∑ i, (v i - (∑ k, v k * w k) * w i) ^ 2 := fun v hv => by
    rw [nullExpose_apply, ← one_sub_dot_sq hv hw]
    simp only [unitSphere, Set.mem_ofPred_eq] at hv; rw [hv]; ring
  refine ⟨dotL (nullExposeCoef w), 1 - w 0 ^ 2, ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    rw [hval v hv]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · rintro _ ⟨v, hv, rfl⟩ h0
    have h1 : (∑ i, v i * w i) ^ 2 = 1 := by
      have := nullExpose_apply w v
      simp only [unitSphere, Set.mem_ofPred_eq] at hv
      rw [hv] at this; linarith
    rw [eq_smul_of_dot_sq hv hw h1, rankOneMap_smul, h1, one_smul]
  · rw [hval w hw]
    have h1 : ∑ k, w k * w k = 1 := by
      have := hw; simp only [unitSphere, Set.mem_ofPred_eq] at this
      rw [← this]; exact Finset.sum_congr rfl fun k _ => by ring
    simp [h1]

theorem nullity_affineSpan : affineSpan ℝ nullityBody = ⊤ := by
  rw [nullityBody, affineSpan_convexHull]
  have h0 : (0 : U 9) ∈ rankOneMap '' unitSphere 4 :=
    ⟨Pi.single 0 1, by simp [unitSphere, Fin.sum_univ_four], rankOneMap_e0⟩
  have hP : ∀ v ∈ unitSphere 4, rankOneMap v ∈ vectorSpan ℝ (rankOneMap '' unitSphere 4) :=
    fun v hv => by simpa using vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem rankOneMap hv) h0
  have hu : ∀ (i j : Fin 4) (a b : ℝ), a ^ 2 + b ^ 2 = 1 → i ≠ j →
      (Pi.single i a + Pi.single j b : U 4) ∈ unitSphere 4 := by
    intro i j a b hab hij
    simp only [unitSphere, Set.mem_ofPred_eq]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, Pi.single_apply] at hij ⊢ <;>
      linarith
  have he : ∀ i : Fin 4, (Pi.single i 1 : U 4) ∈ unitSphere 4 := by
    intro i; fin_cases i <;> simp [unitSphere, Fin.sum_univ_four]
  set V := vectorSpan ℝ (rankOneMap '' unitSphere 4)
  have hd : ∀ i : Fin 4, i ≠ 0 → rankOneMap (Pi.single i 1) ∈ V := fun i _ => hP _ (he i)
  have hm : ∀ i j : Fin 4, i ≠ j →
      rankOneMap (Pi.single i (3 / 5) + Pi.single j (4 / 5)) ∈ V :=
    fun i j hij => hP _ (hu i j _ _ (by norm_num) hij)
  refine affineSpan_eq_top_of_single ⟨0, h0⟩ fun k => ?_
  fin_cases k
  · have := V.sub_mem (V.smul_mem (25 / 12) (hm 0 1 (by decide)))
      (V.smul_mem (4 / 3) (hd 1 (by decide)))
    convert this using 1; ext i; fin_cases i <;> simp [rankOneMap, Pi.single_apply] <;> norm_num
  · have := V.sub_mem (V.smul_mem (25 / 12) (hm 0 2 (by decide)))
      (V.smul_mem (4 / 3) (hd 2 (by decide)))
    convert this using 1; ext i; fin_cases i <;> simp [rankOneMap, Pi.single_apply] <;> norm_num
  · have := V.sub_mem (V.smul_mem (25 / 12) (hm 0 3 (by decide)))
      (V.smul_mem (4 / 3) (hd 3 (by decide)))
    convert this using 1; ext i; fin_cases i <;> simp [rankOneMap, Pi.single_apply] <;> norm_num
  · convert hd 1 (by decide) using 1; ext i; fin_cases i <;> simp [rankOneMap]
  · have := V.sub_mem (V.sub_mem (V.smul_mem (25 / 12) (hm 1 2 (by decide)))
      (V.smul_mem (3 / 4) (hd 1 (by decide)))) (V.smul_mem (4 / 3) (hd 2 (by decide)))
    convert this using 1; ext i; fin_cases i <;> simp [rankOneMap, Pi.single_apply] <;> norm_num
  · have := V.sub_mem (V.sub_mem (V.smul_mem (25 / 12) (hm 1 3 (by decide)))
      (V.smul_mem (3 / 4) (hd 1 (by decide)))) (V.smul_mem (4 / 3) (hd 3 (by decide)))
    convert this using 1; ext i; fin_cases i <;> simp [rankOneMap, Pi.single_apply] <;> norm_num
  · convert hd 2 (by decide) using 1; ext i; fin_cases i <;> simp [rankOneMap]
  · have := V.sub_mem (V.sub_mem (V.smul_mem (25 / 12) (hm 2 3 (by decide)))
      (V.smul_mem (3 / 4) (hd 2 (by decide)))) (V.smul_mem (4 / 3) (hd 3 (by decide)))
    convert this using 1; ext i; fin_cases i <;> simp [rankOneMap, Pi.single_apply] <;> norm_num
  · convert hd 3 (by decide) using 1; ext i; fin_cases i <;> simp [rankOneMap]

/-- **Example 8.3** (condition (i) fails). In the coordinates above, `St₄(ℝ)` is compact and
convex, spans `ℝ⁹`, and its extreme points are the `vvᵀ`, `|v| = 1`. At `p = e₀e₀ᵀ` it is a smooth
local graph whose pencil of Hessians is all of `Sym₃`, with nonzero singular positive
semidefinite members of nullity one and of nullity two. For every `C²` local graph of the extreme
points at `p`: `m = 3`, `b = 6`, (ii) and (iii) hold, and (i) fails for every `k`. -/
theorem orderFourPencil :
    IsCompact nullityBody ∧ Convex ℝ nullityBody ∧ affineSpan ℝ nullityBody = ⊤ ∧
    Set.extremePoints ℝ nullityBody = rankOneMap '' unitSphere 4 ∧
    GraphAt ∞ (Set.extremePoints ℝ nullityBody) 0 3 6 nullityChart ∧
    Set.range (pencilMat nullityChart) = {Q | Q.IsSymm} ∧
    (∃ Q ∈ Set.range (pencilMat nullityChart), SingularPSD Q ∧
      Module.finrank ℝ (LinearMap.ker Q.mulVecLin) = 1) ∧
    (∃ Q ∈ Set.range (pencilMat nullityChart), SingularPSD Q ∧
      Module.finrank ℝ (LinearMap.ker Q.mulVecLin) = 2) ∧
    ∀ (m b : ℕ) (f : U m → U b),
      GraphAt 2 (Set.extremePoints ℝ nullityBody) 0 m b f →
      m = 3 ∧ b = 6 ∧ CondII f ∧ CondIII f ∧ ∀ k, ¬ CondI f k := by
  have hg : GraphAt ∞ (Set.extremePoints ℝ nullityBody) 0 3 6 nullityChart := by
    rw [nullity_extreme]; exact ⟨_, _, _, nullity_isGraph⟩
  refine ⟨ProjectiveFaces.Hull.compactHull
      ((isCompact_unitSphere 4).image continuous_rankOneMap), convex_convexHull ℝ _,
    nullity_affineSpan, nullity_extreme, hg, nullity_range, nullity_kernel_one,
    nullity_kernel_two, ?_⟩
  intro m b f hf
  obtain ⟨hm, hb, hI, hII, hIII, -, -⟩ := chartIndependent le_rfl (GraphAt.mono hg two_le_infty) hf
  subst hm hb
  refine ⟨rfl, rfl, hII.mp nullity_condII, hIII.mp nullity_condIII, fun k hk => ?_⟩
  have hk' := (hI k).mpr hk
  obtain ⟨Q1, hQ1, hs1, h1⟩ := nullity_kernel_one
  obtain ⟨Q2, hQ2, hs2, h2⟩ := nullity_kernel_two
  have := hk' Q1 hQ1 hs1
  have := hk' Q2 hQ2 hs2
  omega

end ProjectiveFaces.PointwiseExamples
