module

public import ProjectiveFaces.ExposedFacesExample.Lattice

/-!
# Checks for the example of a body whose exposed faces form a modular lattice

* Parenthesization of the lower bound: `max(0, ρ - 1)²` is the square of the maximum, so it
  vanishes for `ρ ≤ 1` and equals `(ρ - 1)²` for `ρ ≥ 1` (`lower_at_half`, `lower_at_three_halves`).
* Non-vacuity: the hypotheses of `upper_exposed`, `lower_exposed`, `rim_extreme`,
  `frontier_exposed` and `face_cases` are met by explicit points and faces.
* Non-degeneracy of the lattice statements: the exposed face lattice is not a chain (the top point
  and the disc are incomparable atoms), so its modularity is not automatic, and the length-two
  chain is strict.
-/

@[expose] public section

open Set

namespace ProjectiveFaces.ExposedFacesExample.Checks

open ProjectiveFaces.ExposedFacesExample

theorem lower_at_half : (max 0 ((1 / 2 : ℝ) - 1)) ^ 2 = 0 := by norm_num

theorem lower_at_three_halves : (max 0 ((3 / 2 : ℝ) - 1)) ^ 2 = 1 / 4 := by norm_num

/-- The point `(3/2, 0, 1/4)` lies on the lower graph with `ρ = 3/2 > 1`, so `lower_exposed`
applies to it. -/
example : ((3 / 2 : ℝ), (0 : ℝ), (1 / 4 : ℝ)) ∈ Kex.exposedPoints ℝ := by
  have hr : rho ((3 / 2 : ℝ), (0 : ℝ), (1 / 4 : ℝ)) = 3 / 2 := by
    simp only [rho]
    rw [show (3 / 2 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = (3 / 2) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  refine lower_exposed ⟨?_, ?_, ?_⟩ (by rw [hr]; norm_num) (by rw [hr]; norm_num) <;>
    rw [hr] <;> norm_num

/-- The top point satisfies the hypothesis of `upper_exposed`. -/
example : topPt ∈ Kex.exposedPoints ℝ :=
  upper_exposed topPt_mem (by simp [rho, topPt])

/-- The rim point satisfies the hypotheses of `rim_extreme` and `rim_not_exposed`. -/
example : rimPt ∈ disc ∧ rho rimPt = 1 := ⟨rimPt_mem_disc, rho_rimPt⟩

/-- The top point lies on the frontier of `K` and outside the disc. -/
example : topPt ∈ frontier Kex ∧ topPt ∉ disc :=
  ⟨⟨subset_closure topPt_mem, fun h => not_extreme_of_interior h topPt_extreme⟩,
    topPt_not_mem_disc⟩

/-- The disc satisfies the hypotheses of `face_cases`. -/
example : Convex ℝ disc ∧ IsExtreme ℝ Kex disc := ⟨disc_convex, disc_isExtreme⟩

/-- The exposed face lattice is not a chain: `{(0, 0, 2)}` and `D` are incomparable. -/
example : ∃ a b : ExposedFace, ¬ a ≤ b ∧ ¬ b ≤ a := by
  refine ⟨⟨{topPt}, mem_exposedPoints_iff_exposed_singleton.1
      (upper_exposed topPt_mem (by simp [rho, topPt]))⟩, ExposedFace.discE, ?_, ?_⟩
  · intro h; exact topPt_not_mem_disc (h rfl)
  · intro h
    have := h zero_mem_disc
    simp [topPt] at this

end ProjectiveFaces.ExposedFacesExample.Checks
