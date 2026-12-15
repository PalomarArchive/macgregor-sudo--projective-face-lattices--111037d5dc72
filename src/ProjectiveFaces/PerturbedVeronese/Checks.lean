module

public import ProjectiveFaces.PerturbedVeronese.Main

/-!
# Example 8.4: non-vacuity and junk-value checks
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.PerturbedVeronese

open ProjectiveFacesTargets ProjectiveFaces.PointwiseExamples

/-- The hypotheses hold at `ε = 1/4`, so the example is not vacuous. -/
example : ¬ AffIsoOn (body (1 / 4)) (St 3 1) ∧ ¬ ProjEquiv (surf (1 / 4)) (Idem 3 1) := by
  have h := perturbedVeronese (ε := 1 / 4) (by norm_num) (by rw [abs_of_pos] <;> norm_num)
  exact ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

example : ¬ AffIsoOn (body (-1 / 4)) (St 3 1) :=
  (secondForm_dOne (ε := -1 / 4) (by norm_num) (by rw [abs_of_neg] <;> norm_num)).2.2.2.2.2.2.2.2.2.2

/-- Junk values: `Ŷ(0) = 0` (division by `|u|² = 0`), and `Ψ(0) = 0`. -/
example (ε : ℝ) : yhat ε 0 = 0 := yhat_zero ε

example (ε : ℝ) : psi ε 0 = 0 := by
  ext i
  · simp [psi, rr]
  · fin_cases i <;> simp [psi, rr]

/-- The surface point over `e₂` lies at the origin of the coordinates. -/
example (ε : ℝ) : ymap ε ![0, 0, 1] = 0 := by
  funext i; fin_cases i <;> simp [ymap]

end ProjectiveFaces.PerturbedVeronese
