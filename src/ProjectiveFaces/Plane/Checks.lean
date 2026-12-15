module

public import ProjectiveFaces.Plane.Main
public import ProjectiveFaces.Triangle.Checks

/-!
# Checks for Theorem 4.7

Non-vacuity: the hypotheses of `planeState` hold for the real model `St₃(ℝ)` in coordinates
(`ProjectiveFaces.Triangle.Checks.hyps_satisfiable`), and the conclusion then yields an affine
isomorphism of that nonempty body onto `St₃(D)` with a point of `K` sent into `St₃(D)`.
Junk values: `Allowed 3 d` forces `d ∈ {1, 2, 4, 8}`, so `d = 0` and the empty sphere are excluded;
`dim K = 3d + 2 ≥ 5`.
-/

@[expose] public section

namespace ProjectiveFaces.Plane.Checks

open Set Module
open ProjectiveFacesTargets (Mat St Allowed AffIsoOn U)
open ProjectiveFaces.ModelFaces

example : ∃ (K : Set (U matDim)) (d : ℕ), K.Nonempty ∧ Allowed 3 d ∧ 1 ≤ d ∧
    5 ≤ finrank ℝ (vectorSpan ℝ K) ∧
    ∃ (f : U matDim →ᵃ[ℝ] Mat 3) (g : Mat 3 →ᵃ[ℝ] U matDim), ∃ x ∈ K, f x ∈ St 3 d ∧ g (f x) = x := by
  obtain ⟨K, h, e, hK, hcv, hP, -, hT⟩ := ProjectiveFaces.Triangle.Checks.hyps_satisfiable
  obtain ⟨d, hA, ⟨f, g, hf, -, hgf, -⟩, hdim, -⟩ := planeState hK hcv hP
  have hd1 : 1 ≤ d := by
    rcases hA with ⟨-, rfl | rfl | rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  exact ⟨K, d, ⟨e 0, (hT.1 0).1⟩, hA, hd1, by rw [hdim]; omega, f, g, e 0, (hT.1 0).1, hf (hT.1 0).1,
    hgf _ (hT.1 0).1⟩

end ProjectiveFaces.Plane.Checks
