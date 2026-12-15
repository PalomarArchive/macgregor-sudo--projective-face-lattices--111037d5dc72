module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import ProjectiveFaces.LocalSmooth.Defs

/-!
# Hypotheses of the regularity lemma and difference bounds of a fixed order

`InjectiveEllipticHyp F v Ω` collects the hypotheses of the regularity lemma for a fully nonlinear
second-order system `F (s, D²v (s)) = 0`: the set `Ω` is open, `v` is `C²` on `Ω`, `F` is smooth on an
open set containing the graph `{(s, D²v s)}` of the Hessian, the equation holds on `Ω`, and the
linearized symbol `c ↦ ∂₂F (s, D²v s) [ξ ⊗ ξ ⊗ c]` is injective for every `s ∈ Ω` and nonzero
covector `ξ`.

`DiffBoundAt g Ω j` is the order-`j` part of `LocalSmooth.LocalDiffBound`: near every point of `Ω`,
the square integral of the `j`-th forward difference with step `h` is `O(‖h‖^(2j))`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace ProjectiveFaces.Nested

variable {V W G : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- The hypotheses of the regularity lemma for `F (s, D²v s) = 0` on the open set `Ω`, with an
injective linearized symbol. The partial derivative `∂₂F (s, X) [Y]` is written
`fderiv ℝ F (s, X) (0, Y)`, and `ξ.smulRight (ξ.smulRight c)` is the bilinear form
`(a, b) ↦ ξ a • ξ b • c`. -/
structure InjectiveEllipticHyp (F : V × (V →L[ℝ] V →L[ℝ] W) → G) (v : V → W) (Ω : Set V) :
    Prop where
  isOpen : IsOpen Ω
  contDiffOn : ContDiffOn ℝ 2 v Ω
  smooth : ∃ U : Set (V × (V →L[ℝ] V →L[ℝ] W)), IsOpen U ∧
    (∀ s ∈ Ω, (s, fderiv ℝ (fderiv ℝ v) s) ∈ U) ∧ ContDiffOn ℝ ∞ F U
  eqn : ∀ s ∈ Ω, F (s, fderiv ℝ (fderiv ℝ v) s) = 0
  symbol : ∀ s ∈ Ω, ∀ ξ : V →L[ℝ] ℝ, ξ ≠ 0 →
    Function.Injective fun c : W => fderiv ℝ F (s, fderiv ℝ (fderiv ℝ v) s)
      (0, ξ.smulRight (ξ.smulRight c))

section Measure

variable [MeasurableSpace V] [BorelSpace V]

/-- Local `L²` bound of order `j` on forward differences: near every `x ∈ Ω` there are `r > 0` with
`closedBall x (2r) ⊆ Ω` and `C` with `∫_{ball x r} ‖δ_h^j g‖² ≤ C ‖h‖^(2j)` for `‖h‖ ≤ r`. -/
def DiffBoundAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : V → E) (Ω : Set V) (j : ℕ) : Prop :=
  ∀ x ∈ Ω, ∃ r > 0, ∃ C : ℝ, Metric.closedBall x (2 * r) ⊆ Ω ∧
    ∀ h : V, ‖h‖ ≤ r →
      ∫ y in Metric.ball x r, ‖((fwdDiff h)^[j] g) y‖ ^ 2 ≤ C * ‖h‖ ^ (2 * j)

theorem localDiffBound_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : V → E) (Ω : Set V) :
    LocalSmooth.LocalDiffBound g Ω ↔ ∀ j : ℕ, 1 ≤ j → DiffBoundAt g Ω j :=
  Iff.rfl

end Measure

end ProjectiveFaces.Nested
