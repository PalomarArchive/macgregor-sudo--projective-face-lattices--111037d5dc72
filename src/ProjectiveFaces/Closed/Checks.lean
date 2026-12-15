module

public import ProjectiveFaces.Closed.Main

/-!
# Checks for the closed-set reduction

Non-vacuity of the hypotheses of `linealitySplit` (a half-plane with one-dimensional lineality
space, and a point with zero lineality), of `exists_extremePoint` (a closed half-line), and the
degenerate exponent `ℓ = 0`: multiplying by `ℝ^0` changes nothing up to affine isomorphism.
-/

@[expose] public section

namespace ProjectiveFaces.Closed

open Set Module ProjectiveFacesTargets

/-- The closed upper half-plane `{x ∈ ℝ² | x₀ ≥ 0}`. -/
def halfPlane : Set (U 2) := {x | 0 ≤ x 0}

theorem halfPlane_nonempty : halfPlane.Nonempty := ⟨0, by simp [halfPlane]⟩

theorem halfPlane_isClosed : IsClosed halfPlane :=
  isClosed_le continuous_const (continuous_apply 0)

theorem halfPlane_convex : Convex ℝ halfPlane := by
  intro x hx y hy a b ha hb _
  simp only [halfPlane, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  positivity

/-- The half-plane has a nonzero lineality direction, so its exponent `ℓ` is positive. -/
theorem halfPlane_lineality : (Pi.single 1 1 : U 2) ∈ lineality halfPlane := by
  intro x hx t
  simpa [halfPlane] using hx

theorem halfPlane_finrank_pos :
    0 < finrank ℝ (Submodule.span ℝ (lineality halfPlane)) := by
  apply Nat.pos_of_ne_zero
  rw [Ne, Submodule.finrank_eq_zero]
  intro h
  have h1 := Submodule.subset_span (R := ℝ) halfPlane_lineality
  rw [h] at h1
  have h2 := congrFun ((Submodule.mem_bot ℝ).1 h1) 1
  simp at h2

/-- Non-vacuity of `linealitySplit`: the half-plane satisfies all its hypotheses. -/
example : ∃ W : Submodule ℝ (U 2), IsCompl (Submodule.span ℝ (lineality halfPlane)) W ∧
    IsClosed (halfPlane ∩ (W : Set (U 2))) ∧ LineFree (halfPlane ∩ (W : Set (U 2))) := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span ℝ (lineality halfPlane))
  obtain ⟨-, h1, -, -, h2, -⟩ :=
    linealitySplit halfPlane_nonempty halfPlane_isClosed halfPlane_convex W hW
  exact ⟨W, hW, h1, h2⟩

/-- A point has zero lineality, so its exponent is `ℓ = 0`. -/
theorem point_finrank_zero : finrank ℝ (Submodule.span ℝ (lineality ({0} : Set (U 1)))) = 0 := by
  rw [lineality_singleton, Submodule.span_zero_singleton, finrank_bot]

/-- Junk check for `ℓ = 0`: `ℝ^0` is a single point, so `A × ℝ^0` is affinely isomorphic to `A`. -/
theorem affIsoOn_prod_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (A : Set E) :
    AffIsoOn A (A ×ˢ (univ : Set (U 0))) := by
  refine ⟨(LinearMap.inl ℝ E (U 0)).toAffineMap, (LinearMap.fst ℝ E (U 0)).toAffineMap,
    fun x hx => ⟨hx, trivial⟩, fun y hy => hy.1, fun x _ => rfl, fun y _ => ?_⟩
  exact Prod.ext rfl (funext fun i => i.elim0)

/-- Non-vacuity of `exists_extremePoint`: a closed half-line in `ℝ¹` contains no line. -/
theorem halfLine_lineFree : LineFree ({x : U 1 | 0 ≤ x 0}) := by
  intro x hx v hv
  have h0 : v 0 = 0 := by
    by_contra hne
    have := hv (-(|x 0| + 1) / v 0)
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [div_mul_cancel₀ _ hne] at this
    linarith [le_abs_self (x 0)]
  funext i
  rw [Subsingleton.elim i 0]; exact h0

example : (({x : U 1 | 0 ≤ x 0}).extremePoints ℝ).Nonempty :=
  exists_extremePoint (isClosed_le continuous_const (continuous_apply 0))
    (by
      intro x hx y hy a b ha hb _
      simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
      positivity)
    ⟨0, by simp⟩ halfLine_lineFree

end ProjectiveFaces.Closed
