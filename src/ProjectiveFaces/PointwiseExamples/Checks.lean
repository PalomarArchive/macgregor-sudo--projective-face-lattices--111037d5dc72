module

public import ProjectiveFaces.PointwiseExamples.Sphere
public import ProjectiveFaces.PointwiseExamples.Quartic
public import ProjectiveFaces.PointwiseExamples.Nullity
public import ProjectiveFaces.PointwiseExamples.NullityPSD
public import ProjectiveFaces.Pencil.Point

/-!
# Checks for Examples 8.1–8.3

Non-vacuity: each example supplies a point and a `C²` local graph of the extreme points of a
compact convex body spanning its space, with the stated pattern of conditions; Example 8.1
discharges every hypothesis of `pencilAtPoint` (with `k = 1`) and the conclusion `N ≠ 3k + 2`
matches the failure of (iii). Junk values: outside `|t|² ≤ 1/4` the root `α` takes the junk
value `1/2`; the charts are only used on their open domains.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace ProjectiveFaces.PointwiseExamples

open ProjectiveFacesTargets ProjectiveFaces.Graph

/-- Example 8.1 realizes (i) with `k = 1` and (ii) without (iii). -/
example : ∃ (p : U 6) (b : ℕ) (f : U 2 → U b), p ∈ Set.extremePoints ℝ quarticBody ∧
    GraphAt 2 (Set.extremePoints ℝ quarticBody) p 2 b f ∧ CondI f 1 ∧ CondII f ∧ ¬ CondIII f := by
  obtain ⟨-, -, -, hext, -, -, hemb, hpen⟩ := quarticLift
  have hp : quarticMap (Pi.single 0 1) ∈ Set.extremePoints ℝ quarticBody := by
    rw [hext]; exact ⟨_, by simp [unitSphere, Fin.sum_univ_three], rfl⟩
  obtain ⟨b, f, hf⟩ := hemb _ hp
  have hf2 := GraphAt.mono hf two_le_infty
  obtain ⟨-, -, -, h1, h2, h3⟩ := hpen _ hp _ _ f hf2
  exact ⟨_, b, f, hp, hf2, h1, h2, h3⟩

/-- Example 8.1 discharges every hypothesis of `pencilAtPoint`; its conclusion gives `m = 2`,
`3k + 2 ≤ N` and, since (iii) fails, `N ≠ 3k + 2`. -/
example : ∃ (b : ℕ) (f : U 2 → U b), 3 * 1 + 2 ≤ 6 ∧ ¬ (6 = 3 * 1 + 2) ∧
    Module.finrank ℝ (Submodule.span ℝ (Set.range (pencilMat f))) = 1 + 2 := by
  obtain ⟨hK, hcv, hfull, hext, -, -, hemb, hpen⟩ := quarticLift
  have hp : quarticMap (Pi.single 0 1) ∈ Set.extremePoints ℝ quarticBody := by
    rw [hext]; exact ⟨_, by simp [unitSphere, Fin.sum_univ_three], rfl⟩
  obtain ⟨b, f, hf⟩ := hemb _ hp
  have hf2 := GraphAt.mono hf two_le_infty
  obtain ⟨-, -, -, h1, h2, h3⟩ := hpen _ hp _ _ f hf2
  obtain ⟨⟨-, -, -, hfin⟩, ⟨hN, hiff⟩, -⟩ := ProjectiveFaces.Pencil.pencilAtPoint quarticBody
    ⟨_, (extremePoints_subset hp)⟩ hK hcv hfull _ hp f hf2 (by norm_num) 1 h1 h2
  exact ⟨b, f, hN, fun h => h3 (hiff.mp h), hfin⟩

/-- Example 8.2 realizes (i) with `k = 1` and (iii) without (ii). -/
example : ∃ (f : U 3 → U 2), spherePoint ∈ Set.extremePoints ℝ sphereBody ∧
    GraphAt 2 (Set.extremePoints ℝ sphereBody) spherePoint 3 2 f ∧ CondI f 1 ∧ CondIII f ∧
      ¬ CondII f := by
  obtain ⟨-, -, -, hext, -, hg, -, -, hall⟩ := sphereGraph
  have hp : spherePoint ∈ Set.extremePoints ℝ sphereBody := by
    rw [hext]; exact ⟨_, by simp [unitSphere, Fin.sum_univ_four], rfl⟩
  have hg2 := GraphAt.mono hg two_le_infty
  obtain ⟨-, -, h1, h3, h2⟩ := hall 3 2 _ hg2
  exact ⟨_, hp, hg2, h1, h3, h2⟩

/-- Example 8.3 realizes (ii) and (iii) without (i) for any `k`. -/
example : ∃ (f : U 3 → U 6), (0 : U 9) ∈ Set.extremePoints ℝ nullityBody ∧
    GraphAt 2 (Set.extremePoints ℝ nullityBody) 0 3 6 f ∧ CondII f ∧ CondIII f ∧
      ∀ k, ¬ CondI f k := by
  obtain ⟨-, -, -, hext, hg, -, -, -, hall⟩ := orderFourPencil
  have hp : (0 : U 9) ∈ Set.extremePoints ℝ nullityBody := by
    rw [hext]; exact ⟨_, by simp [unitSphere, Fin.sum_univ_four], rankOneMap_e0⟩
  have hg2 := GraphAt.mono hg two_le_infty
  obtain ⟨-, -, h2, h3, h1⟩ := hall 3 6 _ hg2
  exact ⟨_, hp, hg2, h2, h3, h1⟩

/-- The body of Example 8.3 contains a full-rank point (`I/4`), so it is not a lower-dimensional
junk set. -/
example : (![0, 0, 0, 1 / 4, 0, 0, 1 / 4, 0, 1 / 4] : U 9) ∈ nullityBody := by
  rw [nullityBody_eq_psd]
  show (symOfCoord _).PosSemidef
  have : symOfCoord ![0, 0, 0, 1 / 4, 0, 0, 1 / 4, 0, 1 / 4] =
      Matrix.diagonal ![1 / 4, 1 / 4, 1 / 4, 1 / 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [symOfCoord]
  rw [this, Matrix.posSemidef_diagonal_iff]
  intro i; fin_cases i <;> norm_num

/-- Junk value: off its domain `α` is `1/2` (the square root of a negative number is `0`). -/
example : alpha (![1, 0] : U 2) = 1 / 2 := by
  simp [alpha, Fin.sum_univ_two]
  norm_num

end ProjectiveFaces.PointwiseExamples
