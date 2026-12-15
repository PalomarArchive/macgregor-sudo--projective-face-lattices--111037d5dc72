module

public import ProjectiveFaces.ProjExample.Main

/-!
# Checks for the projection example

* Non-vacuity: an exposing family of `St 3 1` exists, so `midpointDistortion` applies; and the
  projection theorem (Proposition 3.2) applies to `St 3 1` at the explicit centre.
* Junk values: `normalizedImage` divides by the height; at height zero it returns `0`. The example
  only evaluates it at heights `1/2`, `1` and `3/4`, all stated or computed in the proof.
-/

@[expose] public section

namespace ProjectiveFaces.ProjExample.Checks

open ProjectiveFacesTargets ProjectiveFaces.ProjExample ProjectiveFaces.Projection
open ProjectiveFaces.Spectral

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- The hypothesis of `midpointDistortion` is satisfiable. -/
example : ∃ h, IsExposingFamily (St 3 1) h :=
  exists_exposingFamily (allowedPackage allowed31).convex_st

/-- `midpointDistortion` applied to an actual exposing family. -/
example : ∃ h : Set (Mat 3) → (ℝ × Mat 3 →ₗ[ℝ] ℝ),
    normalizedImage (projection (St 3 1) h centre baseFace) (midpoint ℝ projA (eDiag 2)) ≠
      midpoint ℝ (normalizedImage (projection (St 3 1) h centre baseFace) projA)
        (normalizedImage (projection (St 3 1) h centre baseFace) (eDiag 2)) := by
  obtain ⟨h, hh⟩ := exists_exposingFamily (allowedPackage allowed31).convex_st
  exact ⟨h, (midpointDistortion hh).2.2.2.2.2.2.2.2.2.2.2⟩

/-- Proposition 3.2 applied to `St 3 1` at the centre: its conclusions hold for this body. -/
example : ∃ d : ℕ, 1 ≤ d ∧ Module.finrank ℝ (vectorSpan ℝ (St 3 1)) = 3 * d + 2 := by
  obtain ⟨hK, hcv, hP, hreg, -, -⟩ := projection_hypotheses
  obtain ⟨h, hh⟩ := exists_exposingFamily hcv
  obtain ⟨d, hd, hdim, -⟩ := (projectFromRegular hK hcv hP hh hreg).2.1
  exact ⟨d, hd, hdim⟩

/-- Junk value: at height zero `normalizedImage` is `0`. -/
example (x : Mat 3) : normalizedImage 0 x = 0 := by simp [normalizedImage]

end ProjectiveFaces.ProjExample.Checks
