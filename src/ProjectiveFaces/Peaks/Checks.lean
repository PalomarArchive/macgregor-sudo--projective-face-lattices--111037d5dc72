module

public import ProjectiveFaces.Peaks.Main
public import ProjectiveFaces.Triangle.Checks

/-!
# Checks for Lemma 4.6

Non-vacuity: for the real model `St_3(ℝ)` in coordinates (`ProjectiveFaces.ModelFaces.modelBody 1`)
with an exposing family, a line face `B` and an extreme point on it exist, so the hypotheses of
`trianglePeaks` are jointly satisfiable; applying it yields a triangle on which the height is the
sum of the three vertex coordinates.

Junk values: the statements use `join K e₁ e₂`, which is the line face through `e₁` and `e₂` only
for distinct extreme points; `trianglePeaks` proves `e₁` is an extreme point off `B`, hence
distinct from `e₂ ∈ B`, and its conclusion `side K e 2 = join K e₁ e₂` identifies the term with the
side of the triangle. `vcoord` divides by an exposing functional at a vertex, positive for a
triangle (`ProjectiveFaces.Triangle.expose_pos`). The maxima are over nonempty compact sets (`K`
and the line face `B`), so no supremum of an empty set enters. No natural-number arithmetic occurs.
-/

@[expose] public section

namespace ProjectiveFaces.Peaks.Checks

open Set
open ProjectiveFacesTargets ProjectiveFaces.ModelFaces
open ProjectiveFaces.Incidence (IsLineFace PlaneFaces)
open ProjectiveFaces.Projection (IsExposingFamily spanLift)
open ProjectiveFaces.Triangle (IsTriangle vcoord)

/-- The hypotheses of Lemma 4.6 are jointly satisfiable, by `St_3(ℝ)`. -/
theorem hyps_satisfiable :
    ∃ (K : Set (U matDim)) (h : Set (U matDim) → (ℝ × U matDim →ₗ[ℝ] ℝ)) (B : Set (U matDim))
      (e₂ : U matDim), IsCompact K ∧ Convex ℝ K ∧ PlaneFaces K ∧ IsExposingFamily K h ∧
      IsLineFace K B ∧ e₂ ∈ B ∩ K.extremePoints ℝ := by
  obtain ⟨K, h, -, hK, hcv, hP, hh, -⟩ := ProjectiveFaces.Triangle.Checks.hyps_satisfiable
  obtain ⟨B, -, hB, -, -⟩ := hP.2.2.2.2
  obtain ⟨b, -, -, hb, -, -, hbB, -⟩ := hP.2.2.2.1 B hB
  exact ⟨K, h, B, b, hK, hcv, hP, hh, hB, hbB, hb⟩

/-- Lemma 4.6 applied to `St_3(ℝ)`: a triangle with `η = a₁ + a₂ + a₃` on `E_K`. -/
example : ∃ (K : Set (U matDim)) (h : Set (U matDim) → (ℝ × U matDim →ₗ[ℝ] ℝ))
    (e : Fin 3 → U matDim), IsTriangle K e ∧
      ∀ z ∈ spanLift K, z.1 = ∑ k, vcoord K h e k z := by
  obtain ⟨K, h, B, e₂, hK, hcv, hP, hh, hB, he₂⟩ := hyps_satisfiable
  obtain ⟨⟨e₁, he₁, -⟩, hrest⟩ := trianglePeaks hK hcv hP hh hB he₂
  obtain ⟨⟨e₃, he₃, -⟩, hfin⟩ := hrest e₁ he₁
  exact ⟨K, h, _, (hfin e₃ he₃).1, (hfin e₃ he₃).2.2.2⟩

end ProjectiveFaces.Peaks.Checks
