module

public import ProjectiveFaces.ProjExample.Basic
public import ProjectiveFaces.Regular.Defs
public import Mathlib.Analysis.Matrix.Normed

/-!
# The projector onto the first axis is a regular centre of `St 3 1`

The line face of `St 3 1` orthogonal to the projector onto the `k`-th axis (`k = 2, 3`) consists
of the matrices `x E₁₁ + (1 - x) E_mm + w (E₁ₘ + E_m₁)` with `x (1 - x) ≥ w²`, where `m` is the
remaining index: a round disc. The projector `E₁₁` is a boundary point of this disc with a unique
supporting line. We prove this directly: a supporting functional `g` at `E₁₁` has
`g(y) - g(E₁₁) = (1 - x) α + w β` on the face; the points with `x = 1/(1+t²)`, `w = t/(1+t²)`
force `t² α + t β ≥ 0` for all real `t`, hence `β = 0`, and `α > 0`.
-/

@[expose] public section

namespace ProjectiveFaces.ProjExample

open ProjectiveFacesTargets ProjectiveFaces.Herm ProjectiveFaces.Spectral ProjectiveFaces.ModelFaces
open ProjectiveFaces.Incidence (IsLineFace PlaneFaces)
open ProjectiveFaces.Regular (IsRegularCentre SmoothAt IsSupportAt)
open Matrix

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- The real diagonal unit matrix at `(i, i)`. -/
def diagR (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b => if a = i ∧ b = i then 1 else 0

/-- The real symmetric matrix with ones at `(0, m)` and `(m, 0)`. -/
def symR (m : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => if (a = 0 ∧ b = m) ∨ (a = m ∧ b = 0) then 1 else 0

theorem eDiag_eq (i : Fin 3) : eDiag i = realMat (diagR i) := rfl

theorem mem_lineSet_eDiag {k : Fin 3} {M : Matrix (Fin 3) (Fin 3) ℝ} :
    realMat M ∈ lineSet 3 1 (eDiag k) ↔
      (M.IsHermitian ∧ (∀ x : Fin 3 → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x)) ∧ M.trace = 1) ∧ M k k = 0 := by
  show realMat M ∈ St 3 1 ∧ hinner (realMat M) (eDiag k) = 0 ↔ _
  rw [realMat_mem_St]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [hinner_eDiag h1.1] at h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [hinner_eDiag h1.1]; exact h2⟩

/-- The index pairs used: `k` is the axis whose projector the line face is orthogonal to, `m` the
remaining axis besides the first. -/
def GoodPair (k m : Fin 3) : Prop := (k = 1 ∧ m = 2) ∨ (k = 2 ∧ m = 1)

/-- Elements of the line face orthogonal to `eDiag k`: `y = x E₀₀ + (1-x) E_mm + w S`. -/
theorem line_rep {k m : Fin 3} (hkm : GoodPair k m) {y : Mat 3} (hy : y ∈ lineSet 3 1 (eDiag k)) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      y = M 0 0 • eDiag 0 + M m m • eDiag m + M 0 m • realMat (symR m) ∧
        M 0 0 + M m m = 1 ∧ 0 ≤ M m m := by
  obtain ⟨M, rfl⟩ := exists_realMat hy.1.1.1
  rw [mem_lineSet_eDiag] at hy
  obtain ⟨⟨hH, hP, htr⟩, hkk⟩ := hy
  have hr := psd_row_zero hH hP hkk
  have hc := psd_col_zero hH hP hkk
  have hs : ∀ a b, M b a = M a b := fun a b => by simpa using congrFun (congrFun hH a) b
  refine ⟨M, ?_, ?_, psd_diag_nonneg hP m⟩
  · rw [eDiag_eq, eDiag_eq, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext a b
    rcases hkm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      fin_cases a <;> fin_cases b <;> simp [diagR, symR, hr, hc, hs 0 1, hs 0 2]
  · simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag] at htr
    rcases hkm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

/-- The test points `(E₀₀ + t² E_mm + t S) / (1 + t²)` of the line face orthogonal to `eDiag k`. -/
noncomputable def testPt (m : Fin 3) (t : ℝ) : Mat 3 :=
  (1 + t ^ 2)⁻¹ • eDiag 0 + (t ^ 2 / (1 + t ^ 2)) • eDiag m + (t / (1 + t ^ 2)) • realMat (symR m)

theorem testPt_mem {k m : Fin 3} (hkm : GoodPair k m) (t : ℝ) :
    testPt m t ∈ lineSet 3 1 (eDiag k) := by
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  set T : Matrix (Fin 3) (Fin 3) ℝ :=
    (1 + t ^ 2)⁻¹ • diagR 0 + (t ^ 2 / (1 + t ^ 2)) • diagR m + (t / (1 + t ^ 2)) • symR m with hT
  have hTe : testPt m t = realMat T := by
    simp only [testPt, hT, eDiag_eq, map_add, map_smul]
  rw [hTe, mem_lineSet_eDiag]
  refine ⟨⟨?_, fun x => ?_, ?_⟩, ?_⟩
  · ext a b
    rcases hkm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      fin_cases a <;> fin_cases b <;> simp [hT, diagR, symR, Matrix.conjTranspose_apply]
  · have key : x ⬝ᵥ (T *ᵥ x) = (1 + t ^ 2)⁻¹ * (x 0 + t * x m) ^ 2 := by
      rw [quad_expand]
      rcases hkm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · simp [hT, diagR, symR, Fin.sum_univ_three]
          field_simp
          try ring
    rw [key]; positivity
  · rcases hkm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp [hT, diagR, symR, Matrix.trace, Fin.sum_univ_three]
        field_simp
  · rcases hkm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hT, diagR, symR]

theorem eDiag_mem_line {k m : Fin 3} (hkm : GoodPair k m) : eDiag m ∈ lineSet 3 1 (eDiag k) := by
  rw [eDiag_eq m, mem_lineSet_eDiag, ← realMat_mem_St, ← eDiag_eq m]
  refine ⟨(allowedPackage allowed31).idem_subset_st (eDiag_mem_idem m), ?_⟩
  rcases hkm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [diagR]

theorem centre_mem_line {k m : Fin 3} (hkm : GoodPair k m) : centre ∈ lineSet 3 1 (eDiag k) := by
  rw [centre, eDiag_eq 0, mem_lineSet_eDiag, ← realMat_mem_St, ← eDiag_eq 0]
  refine ⟨(allowedPackage allowed31).idem_subset_st (eDiag_mem_idem 0), ?_⟩
  rcases hkm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [diagR]

/-- The real part of the `(m, m)` entry, as a linear functional. -/
noncomputable def entryRe (m : Fin 3) : Mat 3 →ₗ[ℝ] ℝ where
  toFun A := (A m m).1.re
  map_add' A B := by simp
  map_smul' r A := by simp

@[simp] theorem entryRe_apply (m : Fin 3) (A : Mat 3) : entryRe m A = (A m m).1.re := rfl

@[simp] theorem realMat_re (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (realMat M i j).1.re = M i j := rfl

/-- Every supporting functional `g` of the line face at the centre has the form
`g y - g(centre) = (1 - x) α` with `α > 0`, where `1 - x` is the `(m, m)` entry of `y`. -/
theorem support_form {k m : Fin 3} (hkm : GoodPair k m) {g : Mat 3 →ₗ[ℝ] ℝ}
    (hg : IsSupportAt (lineSet 3 1 (eDiag k)) centre g) :
    0 < g (eDiag m) - g centre ∧
      ∀ y ∈ lineSet 3 1 (eDiag k), g y - g centre = entryRe m y * (g (eDiag m) - g centre) := by
  set α := g (eDiag m) - g centre with hα
  set β := g (realMat (symR m)) with hβ
  have hc : centre = eDiag 0 := rfl
  -- the value on a represented point
  have hval : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, M 0 0 + M m m = 1 →
      g (M 0 0 • eDiag 0 + M m m • eDiag m + M 0 m • realMat (symR m)) - g centre =
        M m m * α + M 0 m * β := by
    intro M hM
    simp only [map_add, map_smul, smul_eq_mul, hα, hβ, hc]
    have : M 0 0 = 1 - M m m := by linarith
    rw [this]; ring
  -- the test points
  have htest : ∀ t : ℝ, 0 ≤ t ^ 2 * α + t * β := by
    intro t
    have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have hle := hg.1 _ (testPt_mem hkm t)
    have : g (testPt m t) - g centre = (t ^ 2 * α + t * β) / (1 + t ^ 2) := by
      simp only [testPt, map_add, map_smul, smul_eq_mul, hα, hβ, hc]
      field_simp
      ring
    have h2 : 0 ≤ (t ^ 2 * α + t * β) / (1 + t ^ 2) := by linarith
    exact (div_nonneg_iff.mp h2).elim (fun h => h.1) fun h => absurd h.2 (not_le.mpr h1)
  have hβ0 : β = 0 := by
    by_contra hne
    have hpos : 0 < |α| + 1 := by positivity
    have h := htest (-β / (|α| + 1))
    have hb2 : 0 < β ^ 2 := by positivity
    have : (-β / (|α| + 1)) ^ 2 * α + (-β / (|α| + 1)) * β =
        β ^ 2 * (α - |α| - 1) / (|α| + 1) ^ 2 := by
      field_simp; ring
    rw [this] at h
    have hneg : β ^ 2 * (α - |α| - 1) < 0 :=
      mul_neg_of_pos_of_neg hb2 (by linarith [le_abs_self α])
    have := div_neg_of_neg_of_pos hneg (by positivity : (0 : ℝ) < (|α| + 1) ^ 2)
    linarith
  have hform : ∀ y ∈ lineSet 3 1 (eDiag k), g y - g centre = entryRe m y * α := by
    intro y hy
    obtain ⟨M, rfl, hM, -⟩ := line_rep hkm hy
    rw [hval M hM, hβ0]
    have : entryRe m (M 0 0 • eDiag 0 + M m m • eDiag m + M 0 m • realMat (symR m)) = M m m := by
      rcases hkm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [eDiag_eq, diagR, symR]
    rw [this]; ring
  refine ⟨?_, hform⟩
  obtain ⟨y, hy, hlt⟩ := hg.2
  obtain ⟨M, rfl, hM, hnn⟩ := line_rep hkm hy
  have h := hval M hM
  rw [hβ0] at h
  by_contra hα0
  push Not at hα0
  nlinarith

/-- **Smoothness.** The centre is a smooth point of the line face orthogonal to `eDiag k`. -/
theorem smoothAt_centre {k m : Fin 3} (hkm : GoodPair k m) :
    SmoothAt (lineSet 3 1 (eDiag k)) centre := by
  have hf : IsSupportAt (lineSet 3 1 (eDiag k)) centre (entryRe m) := by
    have hc0 : entryRe m centre = 0 := by
      rcases hkm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [centre, eDiag_eq, diagR]
    refine ⟨fun y hy => ?_, eDiag m, eDiag_mem_line hkm, ?_⟩
    · obtain ⟨M, rfl, -, hnn⟩ := line_rep hkm hy
      rw [hc0]
      rcases hkm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simpa [eDiag_eq, diagR, symR] using hnn
    · rw [hc0]
      simp [eDiag_eq, diagR]
  refine ⟨centre_mem_line hkm, ⟨_, hf⟩, fun f g hf' hg' => ?_⟩
  obtain ⟨hfpos, hfform⟩ := support_form hkm hf'
  obtain ⟨hgpos, hgform⟩ := support_form hkm hg'
  refine ⟨(g (eDiag m) - g centre) / (f (eDiag m) - f centre), div_pos hgpos hfpos,
    fun y hy => ?_⟩
  rw [hfform y hy, hgform y hy]
  field_simp

/-- **The centre is a regular centre of `St 3 1`.** It is an extreme point, smooth on the two
distinct line faces orthogonal to the projectors onto the second and the third axis. -/
theorem isRegularCentre_centre : IsRegularCentre (St 3 1) centre := by
  refine ⟨?_, lineSet 3 1 (eDiag 1), lineSet 3 1 (eDiag 2),
    (isLineFace_iff allowed31).2 ⟨_, eDiag_mem_idem 1, rfl⟩,
    (isLineFace_iff allowed31).2 ⟨_, eDiag_mem_idem 2, rfl⟩, ?_,
    smoothAt_centre (Or.inl ⟨rfl, rfl⟩), smoothAt_centre (Or.inr ⟨rfl, rfl⟩)⟩
  · rw [(allowedPackage allowed31).extremePoints_st]
    exact eDiag_mem_idem 0
  · intro heq
    have h2 : eDiag 2 ∈ lineSet 3 1 (eDiag 1) := eDiag_mem_line (Or.inl ⟨rfl, rfl⟩)
    rw [heq] at h2
    have h3 : hinner (eDiag 2) (eDiag 2) = 1 := hinner_idem_self (eDiag_mem_idem 2)
    linarith [h2.2]

end ProjectiveFaces.ProjExample
