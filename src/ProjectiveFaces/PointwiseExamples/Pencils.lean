module

public import ProjectiveFaces.PointwiseExamples.Calculus
public import Mathlib.Algebra.Order.Star.Real

/-!
# Small facts about pencils of Hessians

* In two tangent variables, every nonzero singular matrix has a kernel of dimension one; if the
  pencil contains all symmetric matrices, conditions (i) with `k = 1` and (ii) hold and the pencil
  has dimension three.
* Condition (iii) fails when the pencil has dimension less than the normal dimension `b`.
-/

@[expose] public section

noncomputable section

open ProjectiveFacesTargets ProjectiveFaces.Jet

namespace ProjectiveFaces.PointwiseExamples

variable {m b : ℕ}

/-- The values of the Hessian map form a subspace: the range of `pencilLin`. -/
theorem range_pencilMat_eq (f : U m → U b) :
    Set.range (pencilMat f) = (LinearMap.range (pencilLin f) : Set _) := by
  ext Q; simp [pencilLin_apply]

theorem span_range_pencilMat (f : U m → U b) :
    Submodule.span ℝ (Set.range (pencilMat f)) = LinearMap.range (pencilLin f) :=
  (range_pencilLin f).symm

/-- Members of the pencil are symmetric when `f` is `C²` at `0` (Schwarz). -/
theorem pencilMat_isSymm {f : U m → U b} (hf : ContDiffAt ℝ 2 f 0) (e : Module.Dual ℝ (U b)) :
    (pencilMat f e).IsSymm := by
  have hs := hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  ext i j
  simp only [Matrix.transpose_apply, pencilMat, secondDeriv]
  rw [hs.eq]

/-- A nonzero singular `2 × 2` matrix has a kernel of dimension one. -/
theorem finrank_ker_two {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q ≠ 0) {v : U 2} (hv : v ≠ 0)
    (hQv : Q.mulVec v = 0) : Module.finrank ℝ (LinearMap.ker Q.mulVecLin) = 1 := by
  have h1 : LinearMap.ker Q.mulVecLin ≠ ⊥ := by
    intro h
    rw [Matrix.ker_mulVecLin_eq_bot_iff] at h
    exact hv (h v hQv)
  have h2 : LinearMap.ker Q.mulVecLin ≠ ⊤ := by
    intro h
    apply hQ
    have : Q.mulVecLin = 0 := LinearMap.ker_eq_top.mp h
    have h' : Matrix.toLin' Q = Matrix.toLin' 0 := by
      rw [map_zero]; exact this
    exact Matrix.toLin'.injective h'
  have h3 := Submodule.finrank_lt h2
  have h4 : 0 < Module.finrank ℝ (LinearMap.ker Q.mulVecLin) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr h1)
  simp only [Module.finrank_fin_fun] at h3
  omega

/-- In two tangent variables, if every symmetric matrix belongs to the pencil, conditions (i)
with `k = 1` and (ii) hold. -/
theorem condI_condII_of_two {f : U 2 → U b}
    (hall : ∀ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.IsSymm → Q ∈ Set.range (pencilMat f)) :
    CondI f 1 ∧ CondII f := by
  refine ⟨fun Q _ hQ => ?_, fun v => ?_⟩
  · obtain ⟨hQ0, -, w, hw, hQw⟩ := hQ
    exact finrank_ker_two hQ0 hw hQw
  · by_cases hv : v = 0
    · subst hv
      refine ⟨Matrix.diagonal ![1, 0], hall _ (Matrix.isSymm_diagonal _), ⟨?_, ?_, ?_⟩, ?_⟩
      · intro h; have := congrFun (congrFun h 0) 0; simp at this
      · rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> simp
      · refine ⟨![0, 1], by simp, ?_⟩
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp
    · set w : U 2 := ![-(v 1), v 0]
      have hw : w ≠ 0 := by
        intro h
        apply hv
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp [w] at h0 h1
        ext i; fin_cases i <;> simp [h0, h1]
      have hsymm : (Matrix.vecMulVec w w).IsSymm := by
        ext i j; simp [Matrix.vecMulVec, mul_comm]
      refine ⟨Matrix.vecMulVec w w, hall _ hsymm, ⟨?_, ?_, v, hv, ?_⟩, ?_⟩
      · intro h
        apply hw
        ext i
        have := congrFun (congrFun h i) i
        simpa [Matrix.vecMulVec] using this
      · simpa using Matrix.posSemidef_vecMulVec_self_star w
      · ext i; fin_cases i <;> simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.vecMulVec] <;> ring
      · ext i; fin_cases i <;> simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.vecMulVec] <;> ring

/-- The linear form `Q ↦ Q₀₁ − Q₁₀` on `2 × 2` matrices. -/
def skewTwo : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ where
  toFun Q := Q 0 1 - Q 1 0
  map_add' Q R := by simp; ring
  map_smul' c Q := by simp; ring

/-- The symmetric `2 × 2` matrices. -/
def symTwo : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) := LinearMap.ker skewTwo

theorem mem_symTwo {Q : Matrix (Fin 2) (Fin 2) ℝ} : Q ∈ symTwo ↔ Q.IsSymm := by
  simp only [symTwo, LinearMap.mem_ker, skewTwo, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero]
  constructor
  · intro h; ext i j; fin_cases i <;> fin_cases j <;> simp [h]
  · intro h; exact (congrFun (congrFun h 1) 0)

theorem finrank_symTwo : Module.finrank ℝ symTwo = 3 := by
  have hsurj : LinearMap.range skewTwo = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro x
    refine ⟨Matrix.of ![![0, x], ![0, 0]], ?_⟩
    simp [skewTwo]
  have := LinearMap.finrank_range_add_finrank_ker skewTwo
  rw [hsurj, finrank_top, Module.finrank_self] at this
  have h4 : Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℝ) = 4 := by
    rw [Module.finrank_matrix]; simp
  change Module.finrank ℝ (LinearMap.ker skewTwo) = 3
  omega

/-- In two tangent variables, for `f` of class `C²` at `0`, if every symmetric matrix belongs to
the pencil, the pencil has dimension three. -/
theorem finrank_pencil_two {f : U 2 → U b} (hf : ContDiffAt ℝ 2 f 0)
    (hall : ∀ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.IsSymm → Q ∈ Set.range (pencilMat f)) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (pencilMat f))) = 3 := by
  have : Submodule.span ℝ (Set.range (pencilMat f)) = symTwo := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨e, rfl⟩
      exact mem_symTwo.mpr (pencilMat_isSymm hf e)
    · intro Q hQ
      exact Submodule.subset_span (hall Q (mem_symTwo.mp hQ))
  rw [this, finrank_symTwo]

/-- Condition (iii) fails when the pencil has dimension less than `b`. -/
theorem not_condIII_of_finrank {f : U m → U b}
    (h : Module.finrank ℝ (Submodule.span ℝ (Set.range (pencilMat f))) < b) : ¬ CondIII f := by
  intro h3
  have hinj : Function.Injective (pencilLin f) := h3
  have := LinearMap.finrank_range_of_inj hinj
  rw [← span_range_pencilMat, Subspace.dual_finrank_eq, Module.finrank_fin_fun] at this
  omega

/-- The kernel of a diagonal matrix with exactly one zero entry. -/
theorem ker_diagonal_single {n : ℕ} {d : Fin n → ℝ} {k : Fin n} (hk : d k = 0)
    (hne : ∀ i, i ≠ k → d i ≠ 0) :
    LinearMap.ker (Matrix.diagonal d).mulVecLin = Submodule.span ℝ {Pi.single k 1} := by
  ext v
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · intro hv
    refine ⟨v k, ?_⟩
    ext i
    by_cases hi : i = k
    · subst hi; simp
    · have := congrFun hv i
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at this
      rcases this with h | h
      · exact absurd h (hne i hi)
      · simp [Pi.single_apply, hi, h]
  · rintro ⟨a, rfl⟩
    ext i
    by_cases hi : i = k
    · subst hi; simp [Matrix.mulVec_diagonal, hk]
    · simp [Matrix.mulVec_diagonal, Pi.single_apply, hi]

theorem finrank_span_single {n : ℕ} (k : Fin n) :
    Module.finrank ℝ (Submodule.span ℝ {(Pi.single k 1 : U n)}) = 1 :=
  finrank_span_singleton (by simp)

end ProjectiveFaces.PointwiseExamples
