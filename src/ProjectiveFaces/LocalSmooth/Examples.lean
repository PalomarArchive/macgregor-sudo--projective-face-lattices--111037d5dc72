module

public import ProjectiveFaces.LocalSmooth.Main

/-!
# Non-vacuity checks for `LocalDiffBound` and `smoothOfLocalDifferences`

Constant maps satisfy `LocalDiffBound` on every open set (all differences of order `≥ 1`
vanish), and the hypotheses of `smoothOfLocalDifferences` hold jointly for `v = 0` on the whole
plane and on the zero-dimensional space.
-/

@[expose] public section

open MeasureTheory Metric
open scoped ContDiff

namespace ProjectiveFaces.LocalSmooth

theorem localDiffBound_const {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (c : G) {Ω : Set V} (hΩ : IsOpen Ω) :
    LocalDiffBound (fun _ : V => c) Ω := by
  intro j hj x hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
  refine ⟨δ / 4, by positivity, 0, (closedBall_subset_ball (by linarith)).trans hball,
    fun h _ => ?_⟩
  have hz : (fwdDiff h)^[j] (fun _ : V => c) = fun _ => 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [Function.iterate_succ_apply]
    have : fwdDiff h (fun _ : V => c) = fun _ => 0 := by
      funext y; simp [fwdDiff]
    rw [this]
    clear this hj
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      funext y; simp [fwdDiff]
  simp [hz]

/-- Non-vacuity: the hypotheses hold for `v = 0` on the plane. -/
example : ContDiffOn ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin 2) => (0 : EuclideanSpace ℝ (Fin 1)))
    Set.univ := by
  refine smoothOfLocalDifferences isOpen_univ contDiffOn_const ?_
  have : fderiv ℝ (fderiv ℝ fun _ : EuclideanSpace ℝ (Fin 2) => (0 : EuclideanSpace ℝ (Fin 1))) =
      fun _ => 0 := by
    funext x; simp
  rw [this]
  exact localDiffBound_const 0 isOpen_univ

/-- Dimension zero: the statement applies on the zero space. -/
example : ContDiffOn ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : ℝ)) Set.univ := by
  refine smoothOfLocalDifferences isOpen_univ contDiffOn_const ?_
  have : fderiv ℝ (fderiv ℝ fun _ : EuclideanSpace ℝ (Fin 0) => (0 : ℝ)) = fun _ => 0 := by
    funext x; simp
  rw [this]
  exact localDiffBound_const 0 isOpen_univ

end ProjectiveFaces.LocalSmooth
