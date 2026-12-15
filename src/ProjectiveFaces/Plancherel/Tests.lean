module

public import ProjectiveFaces.Plancherel.Frozen

/-!
# Two-variable test and non-vacuity checks

* `sum_integral_hessian_sq_le_two_pure`: in two variables the whole Hessian is bounded in `L²`
  by the two pure second derivatives, `∑ₐ,ᵦ ∫ (∂ₐ∂ᵦψ)² ≤ 2 (∫ (∂₁²ψ)² + ∫ (∂₂²ψ)²)`. The mixed
  derivative is not among the data, so this genuinely needs the Fourier estimate.
* `pureSecond`, `pureSecond_injective`: the same operator as a map on bilinear forms, whose
  symbol `(ξ₁², ξ₂²)` is injective; `frozenL2` therefore applies to it.
* Non-vacuity and degenerate-case checks for `frozenL2`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace NNReal

noncomputable section

namespace ProjectiveFaces.Plancherel

/-- **Test (b).** In two variables the square integrals of all four second derivatives are
bounded by twice the sum of those of the two pure second derivatives. -/
theorem sum_integral_hessian_sq_le_two_pure {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) :
    ∑ a, ∑ b, ∫ x, (fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.basisFun (Fin 2) ℝ a)
        (EuclideanSpace.basisFun (Fin 2) ℝ b)) ^ 2 ≤
      2 * ((∫ x, (fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.basisFun (Fin 2) ℝ 0)
          (EuclideanSpace.basisFun (Fin 2) ℝ 0)) ^ 2) +
        ∫ x, (fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.basisFun (Fin 2) ℝ 1)
          (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ^ 2) := by
  simp only [Fin.sum_univ_two]
  have h01 := integral_mixed_sq_le hψ hψc (EuclideanSpace.basisFun (Fin 2) ℝ 0)
    (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  have h10 := integral_mixed_sq_le hψ hψc (EuclideanSpace.basisFun (Fin 2) ℝ 1)
    (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  linarith

/-- The operator `B ↦ (B(e₁,e₁), B(e₂,e₂))` on real bilinear forms in two variables. -/
def pureSecond :
    (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).comp
        (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1)))

theorem pureSecond_apply (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (i : Fin 2) :
    pureSecond B i = B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := rfl

/-- The symbol of `pureSecond` is injective: `(ξ₁² c, ξ₂² c) = 0` forces `c = 0` for `ξ ≠ 0`. -/
theorem pureSecond_injective :
    ∀ ξ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ, ξ ≠ 0 →
      Function.Injective fun c : ℝ => pureSecond (ξ.smulRight (ξ.smulRight c)) := by
  intro ξ hξ c c' h
  have hξ' : ∃ i, ξ (EuclideanSpace.single i 1) ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hξ
    ext v
    rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr' v]
    simp [map_sum, hall]
  obtain ⟨i, hi⟩ := hξ'
  have := congrArg (fun y => y i) h
  simp only [pureSecond_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul] at this
  have hi2 : ξ (EuclideanSpace.single i 1) * ξ (EuclideanSpace.single i 1) ≠ 0 :=
    mul_ne_zero hi hi
  have : ξ (EuclideanSpace.single i 1) * ξ (EuclideanSpace.single i 1) * (c - c') = 0 := by
    linear_combination this
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hi2
  · linarith

/-- Non-vacuity of `frozenL2`: the two pure second derivatives in two variables. -/
example : ∃ C : ℝ≥0, ∀ w : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 2 w → HasCompactSupport w →
    eLpNorm (fun x => fderiv ℝ (fderiv ℝ w) x) 2 volume ≤
      C * eLpNorm (fun x => pureSecond (fderiv ℝ (fderiv ℝ w) x)) 2 volume :=
  frozenL2 pureSecond pureSecond_injective

/-- Degenerate case: zero-dimensional source. Every covector vanishes, so the hypothesis is
vacuous and `A = 0` is allowed; the conclusion still holds since the Hessian vanishes. -/
example : ∃ C : ℝ≥0, ∀ w : EuclideanSpace ℝ (Fin 0) → ℝ, ContDiff ℝ 2 w → HasCompactSupport w →
    eLpNorm (fun x => fderiv ℝ (fderiv ℝ w) x) 2 volume ≤
      C * eLpNorm (fun x => (0 : (EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0) →L[ℝ] ℝ)
        →L[ℝ] ℝ) (fderiv ℝ (fderiv ℝ w) x)) 2 volume := by
  refine frozenL2 0 fun ξ hξ => absurd ?_ hξ
  ext v
  have : v = 0 := Subsingleton.elim _ _
  simp [this]

end ProjectiveFaces.Plancherel
