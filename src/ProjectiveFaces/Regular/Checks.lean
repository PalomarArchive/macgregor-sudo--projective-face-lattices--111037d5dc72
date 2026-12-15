module

public import ProjectiveFaces.Regular.Main

/-!
# Checks for smooth points and regular centres

Checks of the definitions: an endpoint of a segment is smooth, its midpoint is not; a corner
of a square is not smooth although it is an extreme point; nothing is smooth on the empty set or on
a point. The theorem `contactDense_of_convex` is applied to a segment.
-/

@[expose] public section

namespace ProjectiveFaces.Regular.Checks

open Set ProjectiveFaces.Regular

theorem linear_real (f : ℝ →ₗ[ℝ] ℝ) (y : ℝ) : f y = y * f 1 := by
  rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- The endpoint `0` of `[0, 1]` is smooth. -/
theorem smoothAt_zero : SmoothAt (Icc (0 : ℝ) 1) 0 := by
  have hsupp : ∀ f : ℝ →ₗ[ℝ] ℝ, IsSupportAt (Icc (0 : ℝ) 1) 0 f → 0 < f 1 := by
    rintro f ⟨-, y, ⟨hy0, -⟩, hy⟩
    rw [map_zero, linear_real f y] at hy
    by_contra h
    push Not at h
    nlinarith
  refine ⟨⟨le_rfl, zero_le_one⟩, ⟨LinearMap.id, fun y hy => by simpa using hy.1,
    1, ⟨zero_le_one, le_rfl⟩, by simp⟩, fun f g hf hg => ?_⟩
  have hf1 := hsupp f hf
  have hg1 := hsupp g hg
  refine ⟨g 1 / f 1, div_pos hg1 hf1, fun y _ => ?_⟩
  rw [map_zero, map_zero, linear_real f y, linear_real g y]
  field_simp
  ring

/-- The midpoint of `[0, 1]` is not smooth (it has no supporting functional). -/
theorem not_smoothAt_half : ¬ SmoothAt (Icc (0 : ℝ) 1) (1 / 2) := by
  rintro ⟨-, ⟨f, hmin, y, -, hy⟩, -⟩
  have h0 := hmin 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hmin 1 ⟨zero_le_one, le_rfl⟩
  rw [map_zero] at h0
  rw [linear_real f (1 / 2)] at h0 h1 hy
  rw [linear_real f y] at hy
  have hf1 : f 1 = 0 := by linarith
  rw [hf1] at hy
  simp at hy

/-- Nothing is smooth on the empty set. -/
example (p : ℝ) : ¬ SmoothAt (∅ : Set ℝ) p := fun h => h.1

/-- Nothing is smooth on a single point (no supporting functional is nonconstant there). -/
example (p : ℝ) : ¬ SmoothAt ({p} : Set ℝ) p := by
  rintro ⟨-, ⟨f, -, y, hy, hlt⟩, -⟩
  rw [mem_singleton_iff] at hy
  rw [hy] at hlt
  exact lt_irrefl _ hlt

/-- The corner `0` of the unit square is not smooth: both coordinates support the square there,
and they are not proportional. -/
theorem not_smoothAt_corner : ¬ SmoothAt (Icc (0 : ℝ × ℝ) 1) 0 := by
  rintro ⟨-, -, huniq⟩
  have hfst : IsSupportAt (Icc (0 : ℝ × ℝ) 1) 0 (LinearMap.fst ℝ ℝ ℝ) :=
    ⟨fun y hy => by simpa using hy.1.1, (1, 0), ⟨by simp [Prod.le_def], by simp [Prod.le_def]⟩,
      by simp⟩
  have hsnd : IsSupportAt (Icc (0 : ℝ × ℝ) 1) 0 (LinearMap.snd ℝ ℝ ℝ) :=
    ⟨fun y hy => by simpa using hy.1.2, (0, 1), ⟨by simp [Prod.le_def], by simp [Prod.le_def]⟩,
      by simp⟩
  obtain ⟨c, hc, h⟩ := huniq _ _ hfst hsnd
  have := h (1, 0) ⟨by simp [Prod.le_def], by simp [Prod.le_def]⟩
  simp at this
  linarith

/-- `contactDense_of_convex` applied to a segment: its endpoint `1` is a limit of smooth points. -/
example : (1 : ℝ) ∈ closure {x | SmoothAt (Icc (0 : ℝ) 1) x} := by
  refine contactDense_of_convex isCompact_Icc (convex_Icc 0 1) ?_
  rw [← intrinsicClosure_sdiff_intrinsicInterior]
  refine ⟨subset_intrinsicClosure ⟨zero_le_one, le_rfl⟩, fun h1 => ?_⟩
  have hsupp : IsSupportAt (Icc (0 : ℝ) 1) 1 (-LinearMap.id) :=
    ⟨fun y hy => by simpa using hy.2, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  exact not_mem_intrinsicInterior_of_support hsupp h1

end ProjectiveFaces.Regular.Checks
