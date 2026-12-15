module

public import ProjectiveFaces.Nested.Basic
public import ProjectiveFaces.Nested.Absorb
public import ProjectiveFaces.Nested.StepCore

/-!
# The induction step of the nested-ball argument

For an order `j ≥ 2`, local `L²` bounds of all orders `1 ≤ i < j` on forward differences of the Hessian
`D²v` of a `C²` solution of `F (s, D²v) = 0` with injective symbol give the bound of order `j`.

Proof (the estimate is `stepCore`, closed here by `absorbSup`): freeze the coefficient
`a₀ = ∂₂F (s₀, D²v s₀)`; on a small ball the coefficient `∂₂F (s, D²v s)` is within `ε` of `a₀`;
apply `δ_h^j` to the equation and expand by Taylor's formula with a telescoped remainder; the
leading term is `a · δ^j D²v`, the products of lower differences are controlled by the discrete
interpolation inequalities (`ProjectiveFaces.Interpolation.stepNorm_le_interpolate`) with constants
times `ε`; two cutoffs between radii `r < R` and the frozen estimate
`ProjectiveFaces.Plancherel.frozenL2` give `X(r) ≤ C ε X(R) + C (R - r)^(-max j 2)` for
`X(t) = ‖h‖^(-j) ‖δ_h^j D²v‖_{L²(B_t)}`, and `ProjectiveFaces.Nested.absorbSup` closes the estimate.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace ProjectiveFaces.Nested

variable {V W G : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- **Induction step** (part of the paper's Lemma 7.3). Under the hypotheses of the regularity lemma,
if the Hessian `D²v` satisfies local `L²` difference bounds of every order `1 ≤ i < j`, where `j ≥ 2`,
then it satisfies the local bound of order `j`. -/
theorem nestedStep {F : V × (V →L[ℝ] V →L[ℝ] W) → G} {v : V → W} {Ω : Set V}
    (hyp : InjectiveEllipticHyp F v Ω) {j : ℕ} (hj : 2 ≤ j)
    (hlow : ∀ i, 1 ≤ i → i < j → DiffBoundAt (fderiv ℝ (fderiv ℝ v)) Ω i) :
    DiffBoundAt (fderiv ℝ (fderiv ℝ v)) Ω j := by
  intro x₀ hx₀
  obtain ⟨ρ, hρ, hball, θ, A, hθ0, hθb, hcore⟩ := stepCore hyp hj hlow x₀ hx₀
  set K := 2 ^ (2 * j) / (1 - θ * 2 ^ (2 * j)) * A / (2 * ρ - ρ) ^ (2 * j)
  refine ⟨ρ, hρ, max K 0, hball, fun h hh => ?_⟩
  rcases eq_or_ne h 0 with rfl | h0
  · have hz : (fwdDiff (0 : V))^[j] (fderiv ℝ (fderiv ℝ v)) = fun _ => 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      rw [Function.iterate_succ_apply]
      have : fwdDiff (0 : V) (fderiv ℝ (fderiv ℝ v)) = fun _ => 0 := by
        funext y; simp [fwdDiff]
      rw [this]
      exact Function.iterate_fixed (by funext y; simp [fwdDiff]) m
    rw [hz]
    have h2j : 2 * j ≠ 0 := by omega
    have hn : ‖(0 : V →L[ℝ] V →L[ℝ] W)‖ = 0 := ContinuousLinearMap.opNorm_zero
    simp [h2j, hn]
  · have hpos : 0 < ‖h‖ := norm_pos_iff.2 h0
    obtain ⟨hbdd, hstep⟩ := hcore h hpos hh
    have hX := absorbSup (X := diffRatio (fderiv ℝ (fderiv ℝ v)) x₀ j h) (r₀ := ρ) (R₀ := 2 * ρ)
      (by linarith) hbdd hθ0 hθb hstep
    have hp : 0 < ‖h‖ ^ (2 * j) := pow_pos hpos _
    rw [diffRatio, div_le_iff₀ hp] at hX
    exact hX.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)

end ProjectiveFaces.Nested
