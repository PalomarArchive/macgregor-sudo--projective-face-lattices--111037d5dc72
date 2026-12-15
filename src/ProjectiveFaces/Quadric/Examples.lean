module

public import ProjectiveFaces.Quadric.Shear
public import CompositionAlgebras.Composition.Instances

/-!
# The hypotheses of the quadric statements are satisfiable

For `D = ℝ`, the exact model `f(s) = J(s)` on `ℝ² → Herm₂(ℝ)` satisfies every hypothesis of
`finiteQuadric`, `liftedNull` and `firstShear`: the projections `π_a(1, s, J s) = J(s - a)` lie on
the cone `det = 0`, so the polarization of `det` is a nonzero symmetric form vanishing on them for
every centre `a`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Quadric.Examples

open CompositionAlgebra ProjectiveFaces.SpinBasic ProjectiveFaces.Quadric

/-- The polarization `J(s, t)` on `ℝ²` as a continuous bilinear map. -/
def jB : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : ((ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) ≃ₗ[ℝ]
      ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ))).toLinearMap ∘ₗ JpairBil (C := ℝ))

theorem jB_apply (s t : ℝ × ℝ) : jB s t = Jpair s t := rfl

/-- The polarization of `det` on `Herm₂(ℝ)` as a continuous bilinear form. -/
def betaB : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : ((ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] ((ℝ × ℝ × ℝ) →L[ℝ] ℝ)).toLinearMap ∘ₗ
      (LinearMap.mk₂ ℝ (fun n m : Herm2 ℝ => beta n m)
        (fun n n' m => by rw [beta_symm, beta_add_right, beta_symm m, beta_symm m n'])
        (fun c n m => by rw [beta_symm, beta_smul_right, beta_symm, smul_eq_mul])
        (fun n m m' => beta_add_right n m m')
        (fun c n m => by rw [beta_smul_right, smul_eq_mul])))

theorem betaB_apply (n m : ℝ × ℝ × ℝ) : betaB n m = beta (C := ℝ) n m := rfl

/-- The exact model graph `f(s) = J(s)`. -/
def fJ (s : ℝ × ℝ) : ℝ × ℝ × ℝ := jB s s

theorem fJ_eq (s : ℝ × ℝ) : fJ s = J s := by
  rw [fJ, jB_apply, Jpair_self]

theorem hasFDerivAt_fJ (s : ℝ × ℝ) : HasFDerivAt fJ (jB s + jB.flip s) s := by
  have := (jB.hasFDerivAt (x := s)).clm_apply (hasFDerivAt_id s)
  show HasFDerivAt (fun y => jB y y) _ s
  simpa using this

theorem fderiv_fJ : fderiv ℝ fJ = fun s => jB s + jB.flip s :=
  funext fun s => (hasFDerivAt_fJ s).fderiv

theorem fderiv_fderiv_fJ (s : ℝ × ℝ) : fderiv ℝ (fderiv ℝ fJ) s = jB + jB.flip := by
  rw [fderiv_fJ]
  exact ((jB.hasFDerivAt (x := s)).add (jB.flip.hasFDerivAt (x := s))).fderiv

/-- The exact model satisfies all hypotheses. -/
theorem model_hypotheses :
    ContDiffOn ℝ 2 fJ Set.univ ∧ fJ 0 = 0 ∧ fderiv ℝ fJ 0 = 0 ∧
    (∀ s t, fderiv ℝ (fderiv ℝ fJ) 0 s t =
      (2 : ℝ) • (LinearEquiv.refl ℝ (Herm2 ℝ)).symm
        (Jpair ((LinearEquiv.refl ℝ (ℝ × ℝ)) s) ((LinearEquiv.refl ℝ (ℝ × ℝ)) t))) ∧
    (∀ a ∈ (Set.univ : Set (ℝ × ℝ)), ∃ Q : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ,
      (∀ x y, Q x y = Q y x) ∧ Q ≠ 0 ∧
      ∀ v ∈ Set.range (fun s : ℝ × ℝ => ((1 : ℝ), s, fJ s)),
        Q (piQ fJ a v) (piQ fJ a v) = 0) := by
  refine ⟨(jB.contDiff.clm_apply contDiff_id).contDiffOn, by simp [fJ], ?_, ?_, ?_⟩
  · rw [fderiv_fJ]; ext <;> simp
  · intro s t
    rw [fderiv_fderiv_fJ]
    simp only [add_apply, ContinuousLinearMap.flip_apply, jB_apply,
      LinearEquiv.refl_symm, LinearEquiv.refl_apply, Jpair_symm t s, two_smul]
  · intro a _
    refine ⟨betaB, fun x y => by simp [betaB_apply, beta_symm], ?_, ?_⟩
    · intro h0
      have := congrArg (fun T : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ => T one one) h0
      simp only [betaB_apply, zero_apply, beta_self] at this
      norm_num [det, one, nf] at this
    · rintro _ ⟨s, rfl⟩
      have hπ : piQ fJ a ((1 : ℝ), s, fJ s) = J (s - a) := by
        rw [piQ_apply, fderiv_fJ]
        simp only [one_smul, add_apply, ContinuousLinearMap.flip_apply,
          jB_apply, fJ_eq]
        have := J_add a (s - a)
        rw [add_sub_cancel] at this
        rw [this, Jpair_symm (s - a) a]
        module
      rw [hπ, betaB_apply, beta_self, det_J]

/-- Non-vacuity of `finiteQuadric`, `liftedNull` and `firstShear`: their hypotheses hold for the
exact model, so each conclusion is obtained. -/
example : ∃ τ : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
    ∀ v ∈ Set.range (fun s : ℝ × ℝ => ((1 : ℝ), s, fJ s)),
      det (C := ℝ) v.2.2 = 0 ∧ act (C := ℝ) (sharp v.2.2) (v.2.1 - τ v.2.2) = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := model_hypotheses
  exact liftedNull (C := ℝ) (LinearEquiv.refl ℝ (ℝ × ℝ)) (LinearEquiv.refl ℝ (Herm2 ℝ))
    isOpen_univ (Set.mem_univ 0) h1 h2 h3 h4 (P := Set.range (fun s : ℝ × ℝ => ((1 : ℝ), s, fJ s))) (fun s _ => ⟨s, rfl⟩) h5

example : True := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := model_hypotheses
  have := finiteQuadric (C := ℝ) (LinearEquiv.refl ℝ (ℝ × ℝ)) (LinearEquiv.refl ℝ (Herm2 ℝ))
    isOpen_univ (Set.mem_univ 0) h1 h2 h3 h4 (P := Set.range (fun s : ℝ × ℝ => ((1 : ℝ), s, fJ s))) (fun s _ => ⟨s, rfl⟩) h5
  have := firstShear (C := ℝ) (LinearEquiv.refl ℝ (ℝ × ℝ)) (LinearEquiv.refl ℝ (Herm2 ℝ))
    isOpen_univ (Set.mem_univ 0) h1 h2 h3 h4 (P := Set.range (fun s : ℝ × ℝ => ((1 : ℝ), s, fJ s))) (fun s _ => ⟨s, rfl⟩) h5
  trivial

/-- Non-vacuity of `shearGraph` (any linear `τ`, here the polarization model and `τ = 0`). -/
example : True := by
  obtain ⟨h1, h2, h3, -, -⟩ := model_hypotheses
  have := shearGraph isOpen_univ (Set.mem_univ 0) h1 h2 h3 (0 : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
  trivial

end ProjectiveFaces.Quadric.Examples
