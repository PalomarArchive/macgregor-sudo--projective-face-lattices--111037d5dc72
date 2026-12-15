module

public import ProjectiveFaces.SecondCentre.Matrix
public import ProjectiveFaces.Quadric.Shear

/-!
# The local linear equivalence of one patch (paper's Lemma 6.5, up to trace normalization)

Assembles the proof of the paper's Lemma 6.5 for a single patch `P` with centre `p = (1, 0, 0)`,
in the linear coordinates `(w, s, H)` of the lemma: the moving quadric, its derivative and the
first shear (`Quadric.firstShear`), the second centre (`secondCentre`), and the signed dyad with
the extension by density (`bigMat_mem_rankOne`). The result `localRayEquiv` is a linear
isomorphism `Φ_P : V ≃ Herm₃(D)` carrying `P` into the real multiples of trace-one idempotents
and the centre to `E₃₃`. The trace normalization, the propagation from patch to patch and the
choice of sign are the remaining paragraphs of the paper's proof.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.SecondCentre

open CompositionAlgebra ProjectiveFaces.SpinBasic ProjectiveFaces.Quadric Filter Set
open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Minors

variable {S N : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
variable {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C]

/-- **Lemma 6.5, one patch** (the second centre, the remaining minor, the signed dyad and the
extension by density). Let `V = ℝ × S × N` with coordinates `(w, s, H)`, `γ : S ≃ D²`,
`h : N ≃ Herm₂(D)`, `D` embedded in the coefficients by `e` with `(3, d)` allowed. Suppose a
set `P ⊆ V` contains the graph `s ↦ (1, s, f s)` over an open `U ∋ 0` of a `C²` map with
`f 0 = 0`, `Df(0) = 0`, `D²f(0)(s, t) = 2 J(s, t)`; every nonempty relatively open part of `P`
spans `V`; and for each `a ∈ U` some nondegenerate symmetric bilinear form on `N ≅ V / T̂_q`,
`q = (1, a, f a)`, vanishes on the projection `π_a(P)` (`Quadric.piQ`). Then there is a linear
isomorphism `Φ : V ≃ Herm₃(D)` with `Φ(P) ⊆ R₃(D)` (real multiples of trace-one idempotents)
and `Φ(1, 0, 0) = E₃₃`. -/
theorem localRayEquiv [Nontrivial C] [FiniteDimensional ℝ S] [FiniteDimensional ℝ N] {d : ℕ}
    (hd : Allowed 3 d) (e : CoefEmb C d) (γ : S ≃ₗ[ℝ] C × C) (h : N ≃ₗ[ℝ] Herm2 C)
    {f : S → N} {U : Set S} (hU : IsOpen U) (hU0 : (0 : S) ∈ U) (hf : ContDiffOn ℝ 2 f U)
    (hf0 : f 0 = 0) (hDf : fderiv ℝ f 0 = 0)
    (hJ : ∀ s t, fderiv ℝ (fderiv ℝ f) 0 s t = (2 : ℝ) • h.symm (Jpair (γ s) (γ t)))
    {P : Set (ℝ × S × N)} (hgraph : ∀ s ∈ U, ((1 : ℝ), s, f s) ∈ P)
    (hspan : ∀ O : Set (ℝ × S × N), IsOpen O → (O ∩ P).Nonempty →
      Submodule.span ℝ (O ∩ P) = ⊤)
    (hQ : ∀ a ∈ U, ∃ Q : N →L[ℝ] N →L[ℝ] ℝ, (∀ x y, Q x y = Q y x) ∧
      (∀ x, (∀ y, Q x y = 0) → x = 0) ∧ ∀ v ∈ P, Q (piQ f a v) (piQ f a v) = 0) :
    ∃ Φ : (ℝ × S × N) ≃ₗ[ℝ] hermSub 3 d,
      (∀ v ∈ P, (Φ v : Mat 3) ∈ rankOne 3 d) ∧
      (Φ ((1 : ℝ), (0 : S), (0 : N)) : Mat 3) = !![0, 0, 0; 0, 0, 0; 0, 0, cone] := by
  -- nondegenerate forms are nonzero
  have hNnt : (h.symm ((1 : ℝ), (0 : ℝ), (0 : C))) ≠ 0 := by
    intro h0
    have := congrArg h h0
    simp at this
  have hQ0 : ∀ a ∈ U, ∃ Q : N →L[ℝ] N →L[ℝ] ℝ, (∀ x y, Q x y = Q y x) ∧ Q ≠ 0 ∧
      ∀ v ∈ P, Q (piQ f a v) (piQ f a v) = 0 := by
    intro a ha
    obtain ⟨Q, hs, hnd, hv⟩ := hQ a ha
    refine ⟨Q, hs, fun hQz => hNnt (hnd _ fun y => by simp [hQz]), hv⟩
  obtain ⟨τ, heqS, hcent, U₁, U₂, g, hU₁U, -, -, hU₂, h0U₂, hg, hg0, hDg, hD2, hbij, -, himg,
    hL⟩ := firstShear γ h hU hU0 hf hf0 hDf hJ hgraph hQ0
  set P' := shear τ '' P with hP'
  have hgraph' : ∀ u ∈ U₂, ((1 : ℝ), u, g u) ∈ P' := by
    intro u hu
    have : ((1 : ℝ), u, g u) ∈ (fun u => ((1 : ℝ), u, g u)) '' U₂ := ⟨u, hu, rfl⟩
    rw [← himg] at this
    obtain ⟨v, ⟨s, hs, rfl⟩, hv⟩ := this
    exact ⟨_, hgraph s (hU₁U hs), hv⟩
  have hJ' : ∀ s t, fderiv ℝ (fderiv ℝ g) 0 s t = (2 : ℝ) • h.symm (Jpair (γ s) (γ t)) := by
    rw [hD2]; exact hJ
  have hQ' : ∀ u ∈ U₂, ∃ Q : N →L[ℝ] N →L[ℝ] ℝ, (∀ x y, Q x y = Q y x) ∧
      (∀ x, (∀ y, Q x y = 0) → x = 0) ∧ ∀ v ∈ P', Q (piQ g u v) (piQ g u v) = 0 := by
    intro u hu
    obtain ⟨a, ha, rfl⟩ := hbij.surjOn hu
    obtain ⟨L, hLv⟩ := hL a ha
    obtain ⟨Q, hs, hnd, hv⟩ := hQ a (hU₁U ha)
    refine ⟨Q.bilinearComp (L.symm : N →L[ℝ] N) (L.symm : N →L[ℝ] N), fun x y => by
      simp [hs], fun x hx => ?_, ?_⟩
    · have h1 : L.symm x = 0 := hnd _ fun y => by
        have := hx (L y)
        simpa using this
      simpa using congrArg L h1
    · rintro _ ⟨v, hvP, rfl⟩
      simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe]
      rw [hLv, ContinuousLinearEquiv.symm_apply_apply]
      exact hv v hvP
  obtain ⟨w', hw1, hw⟩ := secondCentre γ h hU₂ h0U₂ hg hg0 hDg hJ' hgraph' heqS hQ'
  have hspan' : ∀ O : Set (ℝ × S × N), IsOpen O → (O ∩ P').Nonempty →
      Submodule.span ℝ (O ∩ P') = ⊤ := by
    intro O hO hne
    have hset : O ∩ P' = shear τ '' (shear τ ⁻¹' O ∩ P) := by
      rw [hP', image_preimage_inter]
    rw [hset] at hne ⊢
    have hne' : (shear τ ⁻¹' O ∩ P).Nonempty := hne.of_image
    have h1 := hspan _ (hO.preimage (shear τ).continuous) hne'
    have him : (shear τ : (ℝ × S × N) → (ℝ × S × N)) '' (shear τ ⁻¹' O ∩ P) =
        ((shear τ).toLinearEquiv.toLinearMap) '' (shear τ ⁻¹' O ∩ P) := rfl
    rw [him, Submodule.span_image, h1, Submodule.map_top]
    exact LinearEquiv.range _
  have hrank := bigMat_mem_rankOne hd e γ h w' hspan' heqS hw
  refine ⟨(shear τ).toLinearEquiv.trans (bigEquiv hd e γ h w' hw1), ?_, ?_⟩
  · intro v hv
    rw [LinearEquiv.trans_apply, bigEquiv_apply]
    exact hrank _ ⟨v, hv, rfl⟩
  · rw [LinearEquiv.trans_apply, bigEquiv_apply]
    have : (shear τ).toLinearEquiv ((1 : ℝ), (0 : S), (0 : N)) = (1, 0, 0) := hcent
    rw [this, bigMat_centre e γ h w' hw1]

end ProjectiveFaces.SecondCentre
