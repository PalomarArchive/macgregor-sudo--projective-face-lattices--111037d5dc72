module

public import ProjectiveFaces.SpinBasic.Defs
public import Mathlib.Geometry.Convex.Cone.Pointed

/-!
# The null cone and the future cone of `Herm₂(C)`

In the Lorentz coordinates `u = (a + b)/2`, `v = ((a - b)/2, z)` the determinant is
`u² - |v|²`. This file proves that the null cone `{det = 0}` consists exactly of the matrices
`± J(s)`, that the `J(s)` span `Herm₂(C)`, and that the cone they generate is the closed future
cone `{tr ≥ 0, det ≥ 0}`; every element of that cone is `J(s) + J(t)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.SpinBasic

open CompositionAlgebra

variable {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C]

/-- `nf (r • 1) = r²`. -/
theorem nf_smul_one [Nontrivial C] (r : ℝ) : nf (r • (1 : C)) = r ^ 2 := by
  rw [nf_smul, nf_one, mul_one]

/-- A matrix on the future sheet of the null cone (`det n = 0`, `tr n ≥ 0`) is some `J(s)`. -/
theorem exists_J_of_det_eq_zero [Nontrivial C] {n : Herm2 C} (hd : det n = 0)
    (ht : 0 ≤ tr n) : ∃ s : C × C, J s = n := by
  obtain ⟨a, b, z⟩ := n
  simp only [det, tr] at hd ht
  have hz := nf_nonneg z
  have ha : 0 ≤ a := by nlinarith
  have hb : 0 ≤ b := by nlinarith
  rcases ha.lt_or_eq with ha | ha
  · refine ⟨(√a • (1 : C), (1 / √a) • z), ?_⟩
    have hsa : 0 < √a := Real.sqrt_pos.mpr ha
    have hsq : √a ^ 2 = a := Real.sq_sqrt ha.le
    ext
    · simp only [J, nf_smul_one, hsq]
    · simp only [J, nf_smul]
      field_simp
      rw [hsq]; linarith
    · simp only [J, cstar_smul, cstar_one, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]
      field_simp
      simp
  · subst ha
    have hz0 : z = 0 := nf_eq_zero_iff.mp (by linarith)
    subst hz0
    refine ⟨(0, √b • (1 : C)), ?_⟩
    ext
    · simp [J, nf]
    · simp only [J, nf_smul_one, Real.sq_sqrt hb]
    · simp [J]

/-- **The null cone.** `det n = 0` exactly when `n = J(s)` or `n = -J(s)` for some `s`. -/
theorem nullParam [Nontrivial C] (n : Herm2 C) :
    det n = 0 ↔ ∃ s : C × C, n = J s ∨ n = -J s := by
  constructor
  · intro hd
    rcases le_total 0 (tr n) with ht | ht
    · obtain ⟨s, hs⟩ := exists_J_of_det_eq_zero hd ht
      exact ⟨s, Or.inl hs.symm⟩
    · obtain ⟨s, hs⟩ := exists_J_of_det_eq_zero (n := -n) (by rw [det_neg, hd])
        (by rw [tr_neg]; linarith)
      exact ⟨s, Or.inr (by rw [hs, neg_neg])⟩
  · rintro ⟨s, rfl | rfl⟩
    · exact det_J s
    · rw [det_neg, det_J]

/-- The matrices `J(s)` span `Herm₂(C)`. -/
theorem span_range_J [Nontrivial C] : Submodule.span ℝ (Set.range (J (C := C))) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro n
  obtain ⟨a, b, z⟩ := n
  have h1 : J ((1 : C), (0 : C)) = (1, 0, 0) := by ext <;> simp [J, nf_one, nf_eq_ip]
  have h2 : J ((0 : C), (1 : C)) = (0, 1, 0) := by ext <;> simp [J, nf_one, nf_eq_ip]
  have h3 : J ((1 : C), z) = (1, nf z, z) := by ext <;> simp [J, nf_one, nf_eq_ip]
  have key : ((a, b, z) : Herm2 C) = (a - 1) • J ((1 : C), (0 : C))
      + (b - nf z) • J ((0 : C), (1 : C)) + J ((1 : C), z) := by
    rw [h1, h2, h3]; ext <;> simp
  rw [key]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
    first
    | exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    | exact Submodule.subset_span ⟨_, rfl⟩

/-- The null cone `{det = 0}` spans `Herm₂(C)`. -/
theorem span_nullCone [Nontrivial C] : Submodule.span ℝ {n : Herm2 C | det n = 0} = ⊤ := by
  rw [eq_top_iff, ← span_range_J]
  exact Submodule.span_mono (by rintro _ ⟨s, rfl⟩; exact det_J s)

/-- The closed future cone `{tr n ≥ 0, det n ≥ 0}`. -/
def futureCone : Set (Herm2 C) := {n | 0 ≤ tr n ∧ 0 ≤ det n}

/-- On the future cone both diagonal entries are nonnegative. -/
theorem diag_nonneg_of_mem_futureCone {n : Herm2 C} (hn : n ∈ futureCone) :
    0 ≤ n.1 ∧ 0 ≤ n.2.1 := by
  obtain ⟨ht, hd⟩ := hn
  simp only [tr, det] at ht hd
  have := nf_nonneg n.2.2
  constructor <;> nlinarith

/-- The polarized determinant is nonnegative on pairs from the future cone. -/
theorem beta_nonneg {n m : Herm2 C} (hn : n ∈ futureCone) (hm : m ∈ futureCone) :
    0 ≤ beta n m := by
  obtain ⟨ha, hb⟩ := diag_nonneg_of_mem_futureCone hn
  obtain ⟨ha', hb'⟩ := diag_nonneg_of_mem_futureCone hm
  have hd := hn.2
  have hd' := hm.2
  simp only [det] at hd hd'
  simp only [beta]
  have hcs := ip_sq_le n.2.2 m.2.2
  have hz := nf_nonneg n.2.2
  have hz' := nf_nonneg m.2.2
  -- `⟨z, z'⟩² ≤ |z|²|z'|² ≤ (ab)(a'b') ≤ ((ab' + a'b)/2)²`
  have h1 : ip n.2.2 m.2.2 ^ 2 ≤ ((n.1 * m.2.1 + m.1 * n.2.1) / 2) ^ 2 := by
    have : nf n.2.2 * nf m.2.2 ≤ (n.1 * n.2.1) * (m.1 * m.2.1) :=
      mul_le_mul (by linarith) (by linarith) hz' (by nlinarith)
    nlinarith [sq_nonneg (n.1 * m.2.1 - m.1 * n.2.1)]
  have h2 : 0 ≤ (n.1 * m.2.1 + m.1 * n.2.1) / 2 := by positivity
  have := abs_le_of_sq_le_sq' h1 h2
  linarith [this.2]

theorem J_mem_futureCone [Nontrivial C] (s : C × C) : J s ∈ futureCone :=
  ⟨by rw [tr_J]; exact nsq_nonneg s, by rw [det_J]⟩

theorem add_mem_futureCone {n m : Herm2 C} (hn : n ∈ futureCone) (hm : m ∈ futureCone) :
    n + m ∈ futureCone := by
  refine ⟨by rw [tr_add]; linarith [hn.1, hm.1], ?_⟩
  rw [det_add]
  have := beta_nonneg hn hm
  linarith [hn.2, hm.2]

theorem smul_mem_futureCone {r : ℝ} (hr : 0 ≤ r) {n : Herm2 C} (hn : n ∈ futureCone) :
    r • n ∈ futureCone :=
  ⟨by rw [tr_smul]; exact mul_nonneg hr hn.1, by rw [det_smul]; exact mul_nonneg (sq_nonneg r) hn.2⟩

/-- Every element of the future cone is a sum `J(s) + J(t)`. -/
theorem mem_futureCone_iff [Nontrivial C] (n : Herm2 C) :
    n ∈ futureCone ↔ ∃ s t : C × C, n = J s + J t := by
  constructor
  · intro hn
    obtain ⟨ha, hb⟩ := diag_nonneg_of_mem_futureCone hn
    have hd := hn.2
    obtain ⟨a, b, z⟩ := n
    simp only [det] at hd ha hb
    rcases ha.lt_or_eq with ha | ha
    · obtain ⟨s, hs⟩ := exists_J_of_det_eq_zero (n := ((a, nf z / a, z) : Herm2 C))
        (by simp only [det]; field_simp; ring)
        (by simp only [tr]; have := nf_nonneg z; positivity)
      obtain ⟨t, ht⟩ := exists_J_of_det_eq_zero (n := ((0, b - nf z / a, 0) : Herm2 C))
        (by simp [det, nf])
        (by simp only [tr]; rw [zero_add, sub_nonneg, div_le_iff₀ ha]; linarith)
      exact ⟨s, t, by rw [hs, ht]; ext <;> simp⟩
    · subst ha
      have hz0 : z = 0 := nf_eq_zero_iff.mp (by have := nf_nonneg z; linarith)
      subst hz0
      obtain ⟨t, ht⟩ := exists_J_of_det_eq_zero (n := ((0, b, 0) : Herm2 C))
        (by simp [det, nf]) (by simp only [tr]; linarith)
      exact ⟨0, t, by rw [ht, J_zero, zero_add]⟩
  · rintro ⟨s, t, rfl⟩
    exact add_mem_futureCone (J_mem_futureCone s) (J_mem_futureCone t)

/-- **The future cone.** The convex cone generated by the `J(s)` is
`{tr n ≥ 0, det n ≥ 0}`. -/
theorem futureCone_eq_hull [Nontrivial C] :
    ((PointedCone.hull ℝ (Set.range (J (C := C))) : Set (Herm2 C))) = futureCone := by
  ext n
  constructor
  · intro hn
    change n ∈ Submodule.span _ _ at hn
    induction hn using Submodule.span_induction with
    | mem x hx => obtain ⟨s, rfl⟩ := hx; exact J_mem_futureCone s
    | zero => exact ⟨by simp [tr], by simp [det, nf]⟩
    | add x y _ _ hx hy => exact add_mem_futureCone hx hy
    | smul r x _ hx => exact smul_mem_futureCone r.2 hx
  · intro hn
    obtain ⟨s, t, rfl⟩ := (mem_futureCone_iff n).mp hn
    exact Submodule.add_mem _ (PointedCone.subset_hull ⟨s, rfl⟩)
      (PointedCone.subset_hull ⟨t, rfl⟩)

end ProjectiveFaces.SpinBasic

end
