module

public import ProjectiveFaces.Regularity.Main

/-!
# Non-vacuity of the regularity lemma

For all finite-dimensional real inner product spaces `V` and `W`, the hypotheses of
`injectiveEllipticSmooth` hold for the Laplace system `F (s, X) = ∑ₐ X eₐ eₐ` (with values in `W`,
`(eₐ)` an orthonormal basis of `V`), `v = 0` and `Ω = V`: the symbol is `c ↦ ‖ξ‖² c`.

(At this Mathlib pin, elaborating `fderiv ℝ F` for concrete types such as `V = W = ℝ` with
`F : V × (V →L V →L W) → _`, or the norm of a map `(V →L V →L W) →L G`, needs
`set_option maxSynthPendingDepth 3`; the generic statement below needs no option.)
-/

@[expose] public section

open scoped ContDiff

namespace ProjectiveFaces.Regularity

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The Laplace operator `(s, X) ↦ ∑ₐ X eₐ eₐ` as a continuous linear map. -/
noncomputable def laplaceMap (V W : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    V × (V →L[ℝ] V →L[ℝ] W) →L[ℝ] W :=
  ∑ a, ((ContinuousLinearMap.apply ℝ W (stdOrthonormalBasis ℝ V a)).comp
    ((ContinuousLinearMap.apply ℝ (V →L[ℝ] W) (stdOrthonormalBasis ℝ V a)).comp
      (ContinuousLinearMap.snd ℝ V (V →L[ℝ] V →L[ℝ] W))))

omit [FiniteDimensional ℝ W] in
theorem laplaceMap_apply (p : V × (V →L[ℝ] V →L[ℝ] W)) :
    laplaceMap V W p = ∑ a, p.2 (stdOrthonormalBasis ℝ V a) (stdOrthonormalBasis ℝ V a) := by
  simp [laplaceMap]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem hessian_zero (s : V) : fderiv ℝ (fderiv ℝ (0 : V → W)) s = 0 := by
  have : fderiv ℝ (0 : V → W) = 0 := by
    funext x; exact fderiv_const_apply (0 : W)
  rw [this]; exact fderiv_const_apply _

omit [FiniteDimensional ℝ W] in
/-- Non-vacuity: all hypotheses of `injectiveEllipticSmooth` hold jointly, for every `V` and `W`,
with the Laplace system, `v = 0` and `Ω = V`. -/
theorem hypotheses_nonvacuous :
    IsOpen (Set.univ : Set V) ∧ ContDiffOn ℝ 2 (0 : V → W) Set.univ ∧
    (∃ U : Set (V × (V →L[ℝ] V →L[ℝ] W)), IsOpen U ∧
      (∀ s ∈ (Set.univ : Set V), (s, fderiv ℝ (fderiv ℝ (0 : V → W)) s) ∈ U) ∧
      ContDiffOn ℝ ∞ (fun p => laplaceMap V W p) U) ∧
    (∀ s ∈ (Set.univ : Set V), laplaceMap V W (s, fderiv ℝ (fderiv ℝ (0 : V → W)) s) = 0) ∧
    (∀ s ∈ (Set.univ : Set V), ∀ ξ : V →L[ℝ] ℝ, ξ ≠ 0 →
      Function.Injective fun c : W =>
        fderiv ℝ (fun p => laplaceMap V W p) (s, fderiv ℝ (fderiv ℝ (0 : V → W)) s)
          (0, ξ.smulRight (ξ.smulRight c))) := by
  refine ⟨isOpen_univ, contDiffOn_const, ⟨Set.univ, isOpen_univ, fun _ _ => trivial,
    by
      apply ContDiff.contDiffOn; unfold laplaceMap; fun_prop⟩, fun s _ => ?_, fun s _ ξ hξ => ?_⟩
  · rw [hessian_zero, laplaceMap_apply]; simp
  · set e := stdOrthonormalBasis ℝ V
    have hpos : 0 < ∑ a, ξ (e a) * ξ (e a) := by
      by_contra hle
      push Not at hle
      have hz : ∀ a, ξ (e a) = 0 := by
        intro a
        have h0 : ∑ a, ξ (e a) * ξ (e a) = 0 :=
          le_antisymm hle (Finset.sum_nonneg fun a _ => mul_self_nonneg _)
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mul_self_nonneg (ξ (e a)))).1 h0 a
          (Finset.mem_univ a)
        exact mul_self_eq_zero.1 this
      apply hξ
      ext x
      rw [← e.sum_repr x]
      simp [map_sum, hz]
    intro c d hcd
    have key : ∀ c : W, fderiv ℝ (fun p => laplaceMap V W p) (s, fderiv ℝ (fderiv ℝ (0 : V → W)) s)
        (0, ξ.smulRight (ξ.smulRight c)) = (∑ a, ξ (e a) * ξ (e a)) • c := by
      intro c
      rw [show (fun p => laplaceMap V W p) = laplaceMap V W from rfl,
        ContinuousLinearMap.fderiv, laplaceMap_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [ContinuousLinearMap.smulRight_apply, smul_smul, e]
    simp only [key] at hcd
    exact smul_right_injective W hpos.ne' hcd

/-- The conclusion for the witness, obtained from `injectiveEllipticSmooth` (shows the instance
type-checks; the conclusion is of course trivial for `v = 0`). -/
example : ContDiffOn ℝ ∞ (0 : V → W) Set.univ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (hypotheses_nonvacuous (V := V) (W := W))
  exact injectiveEllipticSmooth (G := W) h1 h2 h3 h4 h5

end ProjectiveFaces.Regularity
