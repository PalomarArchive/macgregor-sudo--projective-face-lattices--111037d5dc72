module

public import ProjectiveFaces.Charts.Bilinear

/-!
# Proposition 4.2 and the swapped charts

`bilinearChart` is Proposition 4.2 of the paper for a triangle `e` (the paper's `e₁, e₂, e₃` are
`e 0, e 1, e 2`; its `X, Y, Z` are `sideSpace K h e 1, 0, 2`):

* (i) the side charts `q_X` of `L₁₃ = side K e 1` (pole `e 0`) and `q_Y` of `L₂₃ = side K e 0`
  (pole `e 1`), both normalized by `a₃ = 1`;
* (ii) the representatives `φ(x, y)` of the extreme points off `L₁₂ = side K e 2`, with `μ`
  bilinear.

`chartSwap` gives the two charts stated after the proof in the paper: interchanging `e₁, e₃`, the
extreme points off `L₂₃` have representatives with `a₁ = 1` whose `Y`-coordinate is `ν(x, z)` for a
bilinear `ν : X × Z → Y`; interchanging `e₂, e₃`, the extreme points of `L₁₂` other than `e₁` have
representatives `q_Z(z) e₁ + e₂ + z`.
-/

@[expose] public section

namespace ProjectiveFaces.Charts

open Set Module
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence (IsFaceOf IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines
open ProjectiveFaces.Projection
open ProjectiveFaces.Triangle

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

section Plane

variable (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
  {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h)
include hK hcv hP hh

/-- **Proposition 4.2.** For a triangle `e`:

(i) the extreme points `σ` of `L₁₃ = side K e 1` other than `e 0`, normalized by `a₃ = 1`, are the
vectors `q_X(x) (1, e 0) + (1, e 2) + x`, one for each `x ∈ X = sideSpace K h e 1`, where
`q_X(0) = 0` and `q_X > 0` elsewhere; likewise the extreme points of `L₂₃ = side K e 0` other than
`e 1` are the vectors `q_Y(y) (1, e 1) + (1, e 2) + y`, `y ∈ Y = sideSpace K h e 0`;

(ii) the extreme points off `L₁₂ = side K e 2` have unique representatives
`φ(x, y) = q_X(x) (1, e 0) + q_Y(y) (1, e 1) + (1, e 2) + x + y + μ(x, y)`, `(x, y) ∈ X × Y`, for a
bilinear map `μ : X × Y → Z = sideSpace K h e 2`, and every pair occurs. -/
theorem bilinearChart {e : Fin 3 → V} (hT : IsTriangle K e) :
    ∃ (qX : sideSpace K h e 1 → ℝ) (qY : sideSpace K h e 0 → ℝ)
      (μ : sideSpace K h e 1 →ₗ[ℝ] sideSpace K h e 0 →ₗ[ℝ] sideSpace K h e 2),
      qX 0 = 0 ∧ (∀ x, x ≠ 0 → 0 < qX x) ∧
      (∀ x, ∃! σ, σ ∈ side K e 1 ∩ K.extremePoints ℝ ∧ σ ≠ e 0 ∧
        ∃ t : ℝ, 0 < t ∧ t • liftPt σ = qX x • liftPt (e 0) + liftPt (e 2) + (x : ℝ × V)) ∧
      (∀ σ ∈ side K e 1 ∩ K.extremePoints ℝ, σ ≠ e 0 →
        ∃! x : sideSpace K h e 1, ∃ t : ℝ, 0 < t ∧
          t • liftPt σ = qX x • liftPt (e 0) + liftPt (e 2) + (x : ℝ × V)) ∧
      qY 0 = 0 ∧ (∀ y, y ≠ 0 → 0 < qY y) ∧
      (∀ y, ∃! τ, τ ∈ side K e 0 ∩ K.extremePoints ℝ ∧ τ ≠ e 1 ∧
        ∃ t : ℝ, 0 < t ∧ t • liftPt τ = qY y • liftPt (e 1) + liftPt (e 2) + (y : ℝ × V)) ∧
      (∀ τ ∈ side K e 0 ∩ K.extremePoints ℝ, τ ≠ e 1 →
        ∃! y : sideSpace K h e 0, ∃ t : ℝ, 0 < t ∧
          t • liftPt τ = qY y • liftPt (e 1) + liftPt (e 2) + (y : ℝ × V)) ∧
      (∀ x y, ∃ p ∈ K.extremePoints ℝ, p ∉ side K e 2 ∧ ∃ t : ℝ, 0 < t ∧
        t • liftPt p = qX x • liftPt (e 0) + qY y • liftPt (e 1) + liftPt (e 2) +
          (x : ℝ × V) + (y : ℝ × V) + (μ x y : ℝ × V)) ∧
      (∀ p ∈ K.extremePoints ℝ, p ∉ side K e 2 →
        ∃! xy : sideSpace K h e 1 × sideSpace K h e 0, ∃ t : ℝ, 0 < t ∧
          t • liftPt p = qX xy.1 • liftPt (e 0) + qY xy.2 • liftPt (e 1) + liftPt (e 2) +
            (xy.1 : ℝ × V) + (xy.2 : ℝ × V) + (μ xy.1 xy.2 : ℝ × V)) := by
  obtain ⟨qX, hX0, hXpos, hXex, hXu⟩ := sideChart_gen hK hcv hP hh hT (Equiv.refl _)
    (j := 1) (k := 0) (m := 2) rfl rfl rfl
  obtain ⟨qY, hY0, hYpos, hYex, hYu⟩ := sideChart_gen hK hcv hP hh hT (Equiv.swap 0 1)
    (j := 0) (k := 1) (m := 2) (by decide) (by decide) (by decide)
  obtain ⟨μ, hex, hu⟩ := bilinear_core hK hcv hP hh hT qX qY hXex hXu hYex hYu
  exact ⟨qX, qY, μ, hX0, hXpos, hXex, hXu, hY0, hYpos, hYex, hYu, hex, hu⟩

/-- **The swapped charts** (after Proposition 4.2). For a triangle `e`, with
`X, Y, Z = sideSpace K h e 1, 0, 2`:

* interchanging `e₁` and `e₃` (here `e 0` and `e 2`): the extreme points off `L₂₃ = side K e 0`
  have unique representatives with `a₁ = 1`,
  `q'_X(x) (1, e 2) + q_Z'(z) (1, e 1) + (1, e 0) + x + z + ν(x, z)`, `(x, z) ∈ X × Z`, for a bilinear
  map `ν : X × Z → Y`, and every pair occurs;
* interchanging `e₂` and `e₃` (here `e 1` and `e 2`): the extreme points of `L₁₂ = side K e 2` other
  than `e 0`, normalized by `a₂ = 1`, are the vectors `q_Z(z) (1, e 0) + (1, e 1) + z`, one for each
  `z ∈ Z`, where `q_Z(0) = 0` and `q_Z > 0` elsewhere. -/
theorem chartSwap {e : Fin 3 → V} (hT : IsTriangle K e) :
    (∃ (qX' : sideSpace K h e 1 → ℝ) (qZ' : sideSpace K h e 2 → ℝ)
      (ν : sideSpace K h e 1 →ₗ[ℝ] sideSpace K h e 2 →ₗ[ℝ] sideSpace K h e 0),
      (∀ x z, ∃ p ∈ K.extremePoints ℝ, p ∉ side K e 0 ∧ ∃ t : ℝ, 0 < t ∧
        t • liftPt p = qX' x • liftPt (e 2) + qZ' z • liftPt (e 1) + liftPt (e 0) +
          (x : ℝ × V) + (z : ℝ × V) + (ν x z : ℝ × V)) ∧
      (∀ p ∈ K.extremePoints ℝ, p ∉ side K e 0 →
        ∃! xz : sideSpace K h e 1 × sideSpace K h e 2, ∃ t : ℝ, 0 < t ∧
          t • liftPt p = qX' xz.1 • liftPt (e 2) + qZ' xz.2 • liftPt (e 1) + liftPt (e 0) +
            (xz.1 : ℝ × V) + (xz.2 : ℝ × V) + (ν xz.1 xz.2 : ℝ × V))) ∧
    (∃ qZ : sideSpace K h e 2 → ℝ, qZ 0 = 0 ∧ (∀ z, z ≠ 0 → 0 < qZ z) ∧
      (∀ z, ∃! σ, σ ∈ side K e 2 ∩ K.extremePoints ℝ ∧ σ ≠ e 0 ∧
        ∃ t : ℝ, 0 < t ∧ t • liftPt σ = qZ z • liftPt (e 0) + liftPt (e 1) + (z : ℝ × V)) ∧
      (∀ σ ∈ side K e 2 ∩ K.extremePoints ℝ, σ ≠ e 0 →
        ∃! z : sideSpace K h e 2, ∃ t : ℝ, 0 < t ∧
          t • liftPt σ = qZ z • liftPt (e 0) + liftPt (e 1) + (z : ℝ × V))) := by
  refine ⟨?_, sideChart_gen hK hcv hP hh hT (Equiv.swap 1 2) (j := 2) (k := 0) (m := 1)
    (by decide) (by decide) (by decide)⟩
  have H := bilinearChart hK hcv hP hh (isTriangle_comp_perm hT (Equiv.swap 0 2))
  rw [sideSpace_perm hK hcv hP hT, sideSpace_perm hK hcv hP hT, sideSpace_perm hK hcv hP hT,
    side_perm hK hcv hP hT, side_perm hK hcv hP hT, side_perm hK hcv hP hT] at H
  simp only [Function.comp_apply, show (Equiv.swap (0 : Fin 3) 2) 0 = 2 by decide,
    show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide,
    show (Equiv.swap (0 : Fin 3) 2) 2 = 0 by decide] at H
  obtain ⟨qX', qZ', ν, -, -, -, -, -, -, -, -, hex, hu⟩ := H
  exact ⟨qX', qZ', ν, hex, hu⟩

end Plane

end ProjectiveFaces.Charts
