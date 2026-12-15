module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Local L² bounds on iterated differences

For a map `g : V → G` on a finite-dimensional real inner product space and an open set `Ω ⊆ V`,
`LocalDiffBound g Ω` says that for every order `j ≥ 1` and every point `x ∈ Ω` there are a radius
`r > 0` with `closedBall x (2 r) ⊆ Ω` and a constant `C` such that, for every step `h` with `‖h‖ ≤ r`,
the `j`-th iterated forward difference `δ_h^j g`, where `δ_h g (y) = g (y + h) - g y`
(Mathlib's `fwdDiff h`), satisfies `∫_{ball x r} ‖δ_h^j g‖² ≤ C ‖h‖^(2j)` for Lebesgue measure.
-/

@[expose] public section

open MeasureTheory

namespace ProjectiveFaces.LocalSmooth

/-- Local L² bounds of order `‖h‖^j` on all iterated forward differences of `g` near every point of `Ω`.
The radius `r` and the constant `C` may depend on the order `j` and on the point `x`. -/
def LocalDiffBound {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (g : V → G) (Ω : Set V) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ x ∈ Ω, ∃ r > 0, ∃ C : ℝ, Metric.closedBall x (2 * r) ⊆ Ω ∧
    ∀ h : V, ‖h‖ ≤ r →
      ∫ y in Metric.ball x r, ‖((fwdDiff h)^[j] g) y‖ ^ 2 ≤ C * ‖h‖ ^ (2 * j)

end ProjectiveFaces.LocalSmooth
