module

public import ProjectiveFaces.Canonical
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Local graphs from a parametrization with a smooth left inverse

Let `φ : E → X` be `C^j` (`j ≥ 1`) on an open set `V`, with values in an open set `O` on which a
`C^j` map `ψ : X → E` is defined with `ψ ∘ φ = id` on `V`, and suppose `M ∩ O = φ(V)`. Then at
every point `φ(a)`, `a ∈ V`, the set `M` is a local `C^j` graph over `ℝ^m`, `m = dim E`, in the
sense of `GraphAt`.

The derivative `Λ = Dψ(φ a)` is a left inverse of `Dφ(a)`; the tangent coordinate of `x` is
`Λ (x - φ a)` and the normal coordinate is the component of `x - φ a` in `ker Λ` along the image of
`Dφ(a)`. The inverse function theorem inverts the tangent coordinate along `φ`.

Reference: the inverse function theorem, e.g. J. M. Lee, *Introduction to smooth manifolds*,
2nd ed., Theorem C.34; used in the paper's Lemma 2.7(iii) and Lemma 6.5.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Atlas

open ProjectiveFacesTargets Set Filter Topology

set_option linter.unusedSectionVars false

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Local graph from a parametrization with a smooth left inverse.** -/
theorem graphOfParam {j : WithTop ℕ∞} (hj : 1 ≤ j) {m : ℕ} (hE : Module.finrank ℝ E = m)
    {M O : Set X} {V : Set E} (hV : IsOpen V) (hO : IsOpen O) {φ : E → X} {ψ : X → E}
    (hφ : ContDiffOn ℝ j φ V) (hψ : ContDiffOn ℝ j ψ O) (hφO : MapsTo φ V O)
    (hψφ : ∀ s ∈ V, ψ (φ s) = s) (hM : M ∩ O = φ '' V) {a : E} (ha : a ∈ V) :
    ∃ (b : ℕ) (f : U m → U b), GraphAt j M (φ a) m b f := by
  have hj0 : j ≠ 0 := by
    intro h0; rw [h0] at hj; exact absurd hj (by simp)
  set p := φ a with hp
  have hpO : p ∈ O := hφO ha
  have hφa : HasFDerivAt φ (fderiv ℝ φ a) a :=
    ((hφ.contDiffAt (hV.mem_nhds ha)).differentiableAt hj0).hasFDerivAt
  have hψp : HasFDerivAt ψ (fderiv ℝ ψ p) p :=
    ((hψ.contDiffAt (hO.mem_nhds hpO)).differentiableAt hj0).hasFDerivAt
  set Dφ := fderiv ℝ φ a
  set Λ := fderiv ℝ ψ p
  have hcomp : Λ.comp Dφ = ContinuousLinearMap.id ℝ E := by
    have h1 : HasFDerivAt (ψ ∘ φ) (Λ.comp Dφ) a := hψp.comp a hφa
    have h2 : HasFDerivAt (ψ ∘ φ) (ContinuousLinearMap.id ℝ E) a := by
      refine (hasFDerivAt_id a).congr_of_eventuallyEq ?_
      filter_upwards [hV.mem_nhds ha] with s hs using hψφ s hs
    exact h1.unique h2
  have hleft : ∀ v, Λ (Dφ v) = v := fun v => by
    simpa using congrArg (fun L : E →L[ℝ] E => L v) hcomp
  -- coordinates
  have hfE : Module.finrank ℝ E = Module.finrank ℝ (U m) := by simp [hE]
  let e : E ≃L[ℝ] U m := ContinuousLinearEquiv.ofFinrankEq hfE
  let H : Submodule ℝ X := LinearMap.ker (Λ : X →ₗ[ℝ] E)
  set b := Module.finrank ℝ H with hb
  have hfH : Module.finrank ℝ H = Module.finrank ℝ (U b) := by simp [hb]
  let κ : H ≃L[ℝ] U b := ContinuousLinearEquiv.ofFinrankEq hfH
  have hπmem : ∀ x : X, x - Dφ (Λ x) ∈ H := fun x => by
    show Λ (x - Dφ (Λ x)) = 0
    rw [map_sub, hleft, sub_self]
  obtain ⟨πH, hπ⟩ : ∃ πH : X →ₗ[ℝ] H, ∀ x, (πH x : X) = x - Dφ (Λ x) :=
    ⟨LinearMap.codRestrict H ((LinearMap.id : X →ₗ[ℝ] X) - (Dφ : E →ₗ[ℝ] X) ∘ₗ
      (Λ : X →ₗ[ℝ] E)) (fun x => by simpa using hπmem x), fun x => rfl⟩
  obtain ⟨A, hA1, hA2⟩ : ∃ A : X ≃L[ℝ] U m × U b,
      (∀ x, (A x).1 = e (Λ x)) ∧ ∀ x, (A x).2 = κ (πH x) := by
    let Aₗ : X ≃ₗ[ℝ] U m × U b :=
      { toFun := fun x => (e (Λ x), κ (πH x))
        invFun := fun z => Dφ (e.symm z.1) + (κ.symm z.2 : X)
        map_add' := fun x y => by simp only [map_add, Prod.mk_add_mk]
        map_smul' := fun r x => by simp only [map_smul, RingHom.id_apply, Prod.smul_mk]
        left_inv := fun x => by
          simp only [ContinuousLinearEquiv.symm_apply_apply, hπ]; abel
        right_inv := fun z => by
          have hk : Λ (κ.symm z.2 : X) = 0 := (κ.symm z.2).2
          have h1 : Λ (Dφ (e.symm z.1) + (κ.symm z.2 : X)) = e.symm z.1 := by
            rw [map_add, hleft, hk, add_zero]
          refine Prod.ext ?_ ?_
          · simp only [h1, ContinuousLinearEquiv.apply_symm_apply]
          · have h2 : πH (Dφ (e.symm z.1) + (κ.symm z.2 : X)) = κ.symm z.2 := by
              apply Subtype.ext; rw [hπ, h1]; abel
            simp only [h2, ContinuousLinearEquiv.apply_symm_apply] }
    exact ⟨Aₗ.toContinuousLinearEquiv, fun x => rfl, fun x => rfl⟩
  -- the tangent coordinate along φ
  let g : U m → U m := fun u => e (Λ (φ (a + e.symm u) - p))
  let V' : Set (U m) := (fun u => a + e.symm u) ⁻¹' V
  have hV' : IsOpen V' := hV.preimage (continuous_const.add e.symm.continuous)
  have h0V' : (0 : U m) ∈ V' := by simp [V', ha]
  have hgcd : ContDiffOn ℝ j g V' := by
    have hin : ContDiffOn ℝ j (fun u : U m => a + e.symm u) V' :=
      (contDiff_const.add e.symm.contDiff).contDiffOn
    have := (hφ.comp hin (fun u hu => hu)).sub (contDiffOn_const (c := p))
    exact ((e.contDiff.comp (Λ.contDiff)).comp_contDiffOn this)
  have hg0 : g 0 = 0 := by simp [g, hp]
  have hgD : ∀ u ∈ V', HasFDerivAt g ((e : E →L[ℝ] U m).comp (Λ.comp
      ((fderiv ℝ φ (a + e.symm u)).comp (e.symm : U m →L[ℝ] E)))) u := by
    intro u hu
    have hin : HasFDerivAt (fun u : U m => a + e.symm u) (e.symm : U m →L[ℝ] E) u :=
      (e.symm.hasFDerivAt).const_add a
    have hφu : HasFDerivAt φ (fderiv ℝ φ (a + e.symm u)) (a + e.symm u) :=
      ((hφ.contDiffAt (hV.mem_nhds hu)).differentiableAt hj0).hasFDerivAt
    have := ((hφu.comp u hin).sub_const p)
    exact (e.hasFDerivAt.comp u (Λ.hasFDerivAt.comp u this))
  have hgD0 : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ (U m) : U m ≃L[ℝ] U m) :
      U m →L[ℝ] U m) 0 := by
    convert hgD 0 h0V' using 1
    ext1 v
    simp [Dφ, hleft]
  have hgcd0 : ContDiffAt ℝ j g 0 := hgcd.contDiffAt (hV'.mem_nhds h0V')
  -- the open set where the derivative of g is invertible
  let S₁ : Set (U m) := V' ∩ fderiv ℝ g ⁻¹'
    Set.range (ContinuousLinearEquiv.toContinuousLinearMap : (U m ≃L[ℝ] U m) → _)
  have hS₁ : IsOpen S₁ :=
    (hgcd.continuousOn_fderiv_of_isOpen hV' hj).isOpen_inter_preimage hV'
      ContinuousLinearEquiv.isOpen
  have hS₁D : ∀ u ∈ S₁, ∃ L : U m ≃L[ℝ] U m, HasFDerivAt g (L : U m →L[ℝ] U m) u := by
    rintro u ⟨hu, L, hL⟩
    refine ⟨L, ?_⟩
    have := (hgD u hu).differentiableAt.hasFDerivAt
    rw [← hL] at this; exact this
  have h0S₁ : (0 : U m) ∈ S₁ := ⟨h0V', ContinuousLinearEquiv.refl ℝ (U m), hgD0.fderiv.symm⟩
  obtain ⟨Ψ, hΨcoe, hsrc, h0src⟩ : ∃ Ψ : OpenPartialHomeomorph (U m) (U m),
      (Ψ : U m → U m) = g ∧ (∀ v ∈ Ψ.source, v ∈ S₁) ∧ (0 : U m) ∈ Ψ.source :=
    ⟨(hgcd0.toOpenPartialHomeomorph g hgD0 hj0).restrOpen S₁ hS₁, rfl, fun v hv => hv.2,
      ⟨hgcd0.mem_toOpenPartialHomeomorph_source hgD0 hj0, h0S₁⟩⟩
  have hΨ0 : Ψ 0 = 0 := by rw [hΨcoe]; exact hg0
  have h0tgt : (0 : U m) ∈ Ψ.target := by rw [← hΨ0]; exact Ψ.map_source h0src
  have hΨs0 : Ψ.symm 0 = 0 := by
    conv_lhs => rw [← hΨ0]
    exact Ψ.left_inv h0src
  have hsymm : ∀ u ∈ Ψ.target, ContDiffAt ℝ j Ψ.symm u := by
    intro u hu
    have hv : Ψ.symm u ∈ Ψ.source := Ψ.map_target hu
    obtain ⟨L, hL⟩ := hS₁D _ (hsrc _ hv)
    rw [← hΨcoe] at hL
    exact Ψ.contDiffAt_symm hu hL (by
      rw [hΨcoe]; exact hgcd.contDiffAt (hV'.mem_nhds (hsrc _ hv).1))
  -- the graph function
  let f : U m → U b := fun u => (A (φ (a + e.symm (Ψ.symm u)) - p)).2
  have hgraph : ∀ u ∈ Ψ.target, p + A.symm (u, f u) = φ (a + e.symm (Ψ.symm u)) := by
    intro u hu
    have h1 : (A (φ (a + e.symm (Ψ.symm u)) - p)).1 = u := by
      rw [hA1]
      have : g (Ψ.symm u) = u := by rw [← hΨcoe]; exact Ψ.right_inv hu
      exact this
    have : (u, f u) = A (φ (a + e.symm (Ψ.symm u)) - p) := Prod.ext h1.symm rfl
    rw [this, ContinuousLinearEquiv.symm_apply_apply]; abel
  refine ⟨b, f, A, Ψ.target, O ∩ (fun x => e (ψ x - a)) ⁻¹' Ψ.source, Ψ.open_target, h0tgt,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- smoothness
    intro u hu
    have hv : Ψ.symm u ∈ Ψ.source := Ψ.map_target hu
    have hsV : a + e.symm (Ψ.symm u) ∈ V := (hsrc _ hv).1
    have h1 : ContDiffAt ℝ j (fun u => a + e.symm (Ψ.symm u)) u :=
      contDiffAt_const.add (e.symm.contDiff.contDiffAt.comp u (hsymm u hu))
    have h2 : ContDiffAt ℝ j (fun u => φ (a + e.symm (Ψ.symm u))) u :=
      (hφ.contDiffAt (hV.mem_nhds hsV)).comp u h1
    have h3 : ContDiffAt ℝ j (fun u => A (φ (a + e.symm (Ψ.symm u)) - p)) u :=
      A.contDiff.contDiffAt.comp u (h2.sub (contDiffAt_const (c := p)))
    exact (contDiffAt_snd.comp u h3).contDiffWithinAt
  · simp [f, hΨs0, hp]
  · -- vanishing derivative
    have hs : HasFDerivAt Ψ.symm ((ContinuousLinearEquiv.refl ℝ (U m)).symm : U m →L[ℝ] U m) 0 :=
      Ψ.hasFDerivAt_symm h0tgt (by rw [hΨs0, hΨcoe]; exact hgD0)
    have hin : HasFDerivAt (fun u => a + e.symm (Ψ.symm u))
        ((e.symm : U m →L[ℝ] E).comp ((ContinuousLinearEquiv.refl ℝ (U m)).symm :
          U m →L[ℝ] U m)) 0 :=
      (e.symm.hasFDerivAt.comp 0 hs).const_add a
    have hφ0 : HasFDerivAt φ Dφ (a + e.symm (Ψ.symm 0)) := by
      rw [hΨs0]; simpa using hφa
    let T : X →L[ℝ] U b := (ContinuousLinearMap.snd ℝ (U m) (U b)).comp (A : X →L[ℝ] U m × U b)
    have hc1 : HasFDerivAt (fun u => φ (a + e.symm (Ψ.symm u)))
        (Dφ.comp ((e.symm : U m →L[ℝ] E).comp ((ContinuousLinearEquiv.refl ℝ (U m)).symm :
          U m →L[ℝ] U m))) 0 := hφ0.comp (0 : U m) hin
    have hc2 : HasFDerivAt (fun u => φ (a + e.symm (Ψ.symm u)) - p)
        (Dφ.comp ((e.symm : U m →L[ℝ] E).comp ((ContinuousLinearEquiv.refl ℝ (U m)).symm :
          U m →L[ℝ] U m))) 0 := hc1.sub_const p
    have hf' : HasFDerivAt f (T.comp (Dφ.comp ((e.symm : U m →L[ℝ] E).comp
        ((ContinuousLinearEquiv.refl ℝ (U m)).symm : U m →L[ℝ] U m)))) 0 :=
      T.hasFDerivAt.comp (0 : U m) hc2
    have hzero : (T.comp (Dφ.comp ((e.symm : U m →L[ℝ] E).comp
        ((ContinuousLinearEquiv.refl ℝ (U m)).symm : U m →L[ℝ] U m)))) = 0 := by
      ext1 v
      show (A (Dφ (e.symm v))).2 = 0
      rw [hA2]
      have : πH (Dφ (e.symm v)) = 0 := by
        apply Subtype.ext; rw [hπ, hleft, sub_self]; rfl
      simp [this]
    rw [hzero] at hf'
    exact hf'.fderiv
  · exact ContinuousOn.isOpen_inter_preimage
      (e.continuous.comp_continuousOn (hψ.continuousOn.sub continuousOn_const)) hO Ψ.open_source
  · refine ⟨hpO, ?_⟩
    show e (ψ p - a) ∈ Ψ.source
    rw [hp, hψφ a ha, sub_self, map_zero]; exact h0src
  · ext x
    constructor
    · rintro ⟨hxM, hxO, hxs⟩
      have hx : x ∈ φ '' V := hM ▸ ⟨hxM, hxO⟩
      obtain ⟨s, hs, rfl⟩ := hx
      have hxs' : e (s - a) ∈ Ψ.source := by
        have : e (ψ (φ s) - a) ∈ Ψ.source := hxs
        rwa [hψφ s hs] at this
      refine ⟨Ψ (e (s - a)), Ψ.map_source hxs', ?_⟩
      simp only
      rw [hgraph _ (Ψ.map_source hxs'), Ψ.left_inv hxs',
        ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel]
    · rintro ⟨u, hu, rfl⟩
      simp only
      rw [hgraph u hu]
      have hv : Ψ.symm u ∈ Ψ.source := Ψ.map_target hu
      have hsV : a + e.symm (Ψ.symm u) ∈ V := (hsrc _ hv).1
      have hmem : φ (a + e.symm (Ψ.symm u)) ∈ M ∩ O := hM ▸ ⟨_, hsV, rfl⟩
      refine ⟨hmem.1, hmem.2, ?_⟩
      show e (ψ (φ (a + e.symm (Ψ.symm u))) - a) ∈ Ψ.source
      rw [hψφ _ hsV, add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply]; exact hv

end ProjectiveFaces.Atlas
