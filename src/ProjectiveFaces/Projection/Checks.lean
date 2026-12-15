module

public import ProjectiveFaces.Projection.Main

/-!
# Checks for the projection module

* Non-vacuity of the vocabulary: exposing families exist for every convex set; the segment
  `[0, 1] ⊆ ℝ` is smooth at `0`, with a tangent span.
* Junk value: `projection` is zero when `E_B` and `W_p` are not complementary in `E_K`.

For each admissible coefficient algebra the order-three model has a projective plane of faces
(`ProjectiveFaces.ModelFaces.modelBody_plane`).
-/

@[expose] public section

namespace ProjectiveFaces.Projection.Checks

open Set Module ProjectiveFaces.Projection
open ProjectiveFaces.Regular (SmoothAt IsSupportAt)

example : ∃ h, IsExposingFamily (Icc (0 : ℝ) 1) h := exists_exposingFamily (convex_Icc 0 1)

theorem support_id : IsSupportAt (Icc (0 : ℝ) 1) 0 LinearMap.id :=
  ⟨fun y hy => by simpa using hy.1, ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩⟩

theorem smoothAt_zero : SmoothAt (Icc (0 : ℝ) 1) 0 := by
  refine ⟨⟨le_rfl, zero_le_one⟩, ⟨_, support_id⟩, fun f g hf hg => ?_⟩
  have hlin : ∀ (u : ℝ →ₗ[ℝ] ℝ) (y : ℝ), u y = y * u 1 := fun u y => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hpos : ∀ u : ℝ →ₗ[ℝ] ℝ, IsSupportAt (Icc (0 : ℝ) 1) 0 u → 0 < u 1 := by
    intro u hu
    obtain ⟨y, hy, hlt⟩ := hu.2
    rw [map_zero, hlin u y] at hlt
    by_contra hle
    push Not at hle
    nlinarith [hy.1]
  refine ⟨g 1 / f 1, div_pos (hpos g hg) (hpos f hf), fun y _ => ?_⟩
  rw [map_zero, map_zero, hlin g y, hlin f y]
  field_simp [(hpos f hf).ne']
  ring

example : ∃ T, IsTangentSpan (Icc (0 : ℝ) 1) 0 T :=
  ⟨_, isTangentSpan_tangentSpan smoothAt_zero support_id⟩

/-- Junk value: without complementarity the projection is zero. -/
example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (K : Set V) (h : Set V → (ℝ × V →ₗ[ℝ] ℝ)) (p : V) (B : Set V)
    (hc : ¬ IsCompl (spanLift B)
      (centreSpace K h p ⊔ (Submodule.exists_isCompl (spanLift K)).choose)) :
    projection K h p B = 0 := by
  simp [projection, hc]

end ProjectiveFaces.Projection.Checks
