module

public import ProjectiveFaces.SupportBase.Change

/-!
# Checks for supports and zero sets

Non-vacuity of the support predicates on the interval `[-1, 1] ⊆ ℝ¹`, and degenerate values.
-/

@[expose] public section

namespace ProjectiveFaces.SupportBase.Checks

open Set ProjectiveFacesTargets ProjectiveFaces.SupportBase

/-- The interval `[-1, 1]` in `ℝ¹`. -/
def interval : Set (U 1) := {x | -1 ≤ x 0 ∧ x 0 ≤ 1}

/-- `x ↦ 1 + x` is a normalized support of `[-1, 1]` at `0`, vanishing at `-1`. -/
example : IsSupport interval 0 (1, fun _ => 1) := by
  refine ⟨fun x hx => ?_, by simp [affEval], fun _ => -1, ⟨le_refl _, by norm_num⟩, by
    simp [affEval]⟩
  simp only [affEval, Fin.sum_univ_one, one_mul]
  linarith [hx.1]

/-- Junk value: the empty set has no normalized supports, no zeros and an empty family. -/
example (N : ℕ) (c : U N) (e : ℝ × U N) : ¬ IsSupport (∅ : Set (U N)) c e := by
  rintro ⟨-, -, x, hx, -⟩; exact hx

example (N : ℕ) (e : ℝ × U N) : zeros (∅ : Set (U N)) e = ∅ := by
  simp [zeros]

example (N : ℕ) (c : U N) : supportFamily (∅ : Set (U N)) c = ∅ := by
  rw [fullFamily]; ext e; simp [IsSupport]

/-- Junk value: for the empty set the pair condition holds trivially. -/
example (N : ℕ) (c : U N) : NearPairs (∅ : Set (U N)) c :=
  ⟨univ, isOpen_univ, by simp, by simp⟩

/-- Rescaling at the same point is the identity on normalized supports. -/
example (N : ℕ) (c : U N) (e : ℝ × U N) (h : affEval e c = 1) : renormAt c e = e := by
  simp [renormAt, h]

end ProjectiveFaces.SupportBase.Checks
