module

public import ProjectiveFaces.Quadric.Lifted
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# The first shear

Third step of the proof of the paper's Lemma 6.5. The change of coordinates
`(w, s, H) ↦ (w, s - τ(H), H)` keeps the centre. On the graph it is `s ↦ σ(s) = s - τ(f s)`, whose
derivative at `0` is the identity, so by the inverse function theorem the sheared set is again a
`C²` graph `u ↦ (1, u, g u)` near the centre, with the same second derivative at `0`
(`shearGraph`). The projections along the tangent spaces correspond under the shear up to an
invertible linear map of `N`, `π'_{σ(a)}(shear v) = (I + Dg(σ a) τ) π_a(v)`, so the hypothesis on
quadrics transfers. After the shear by the `τ` of `liftedNull`, every point `(w, s, H)` of the
sheared set satisfies `det H = 0` and `H♯ s = 0` (`firstShear`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Quadric

open CompositionAlgebra ProjectiveFaces.SpinBasic Filter Asymptotics Set
open scoped _root_.Topology

variable {S N : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
variable {C : Type*} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C]

/-- If `B (y - τ (A y)) = A y` for all `y`, then `I + B τ` is a linear automorphism of `N`
(with right inverse `I - A τ`). -/
theorem exists_equiv_add_comp [FiniteDimensional ℝ N] (A B : S →L[ℝ] N) (τ : N →L[ℝ] S)
    (hBA : ∀ y, B (y - τ (A y)) = A y) :
    ∃ L : N ≃L[ℝ] N, ∀ x, L x = x + B (τ x) := by
  let Lm : N →ₗ[ℝ] N := LinearMap.id + ((B.comp τ : N →L[ℝ] N) : N →ₗ[ℝ] N)
  have hLm : ∀ x, Lm x = x + B (τ x) := fun _ => rfl
  have hsurj : Function.Surjective Lm := by
    intro x
    refine ⟨x - A (τ x), ?_⟩
    rw [hLm, map_sub τ, hBA, sub_add_cancel]
  have hinj : Function.Injective Lm := LinearMap.injective_iff_surjective.2 hsurj
  exact ⟨(LinearEquiv.ofBijective Lm ⟨hinj, hsurj⟩).toContinuousLinearEquiv, fun x => hLm x⟩

/-- The projections at corresponding centres differ by `I + Dg(σ a) τ`. -/
theorem piQ_shear (f g : S → N) (τ : N →L[ℝ] S) (a : S) (hga : g (a - τ (f a)) = f a)
    (hBA : ∀ y, fderiv ℝ g (a - τ (f a)) (y - τ (fderiv ℝ f a y)) = fderiv ℝ f a y)
    (v : ℝ × S × N) :
    piQ g (a - τ (f a)) (shear τ v) =
      piQ f a v + fderiv ℝ g (a - τ (f a)) (τ (piQ f a v)) := by
  obtain ⟨w, s, H⟩ := v
  set B := fderiv ℝ g (a - τ (f a))
  set A := fderiv ℝ f a
  simp only [shear_apply, piQ_apply, hga]
  have e1 : s - τ H - w • (a - τ (f a)) = (s - w • a) - τ (H - w • f a) := by
    simp only [map_sub, map_smul, smul_sub]; abel
  rw [e1]
  have e2 := hBA (s - w • a)
  generalize s - w • a = Y at e2 ⊢
  generalize H - w • f a = X
  rw [map_sub B] at e2
  rw [map_sub B, map_sub τ, map_sub B]
  have e3 : B Y = A Y + B (τ (A Y)) := sub_eq_iff_eq_add.mp e2
  rw [e3]
  abel

/-- **The sheared graph.** Let `f` be `C²` on an open `U ∋ 0` with `f 0 = 0`, `Df(0) = 0`, and let
`τ : N → S` be linear. Then `σ(s) = s - τ(f s)` maps an open `U₁ ⊆ U` containing `0` bijectively
onto an open `U₂ ∋ 0`, and `f = g ∘ σ` on `U₁` for a map `g`, `C²` on `U₂`, with `g 0 = 0`,
`Dg(0) = 0` and `D²g(0) = D²f(0)`. The shear maps the graph of `f` over `U₁` onto the graph of
`g` over `U₂`, and for `a ∈ U₁` the projections satisfy
`π^g_{σ(a)}(shear v) = L_a (π^f_a v)` for a linear automorphism `L_a` of `N`. -/
theorem shearGraph [FiniteDimensional ℝ S] [FiniteDimensional ℝ N] {f : S → N} {U : Set S}
    (hU : IsOpen U) (hU0 : (0 : S) ∈ U) (hf : ContDiffOn ℝ 2 f U) (hf0 : f 0 = 0)
    (hDf : fderiv ℝ f 0 = 0) (τ : N →L[ℝ] S) :
    ∃ (U₁ U₂ : Set S) (g : S → N), U₁ ⊆ U ∧ IsOpen U₁ ∧ (0 : S) ∈ U₁ ∧ IsOpen U₂ ∧
      (0 : S) ∈ U₂ ∧ ContDiffOn ℝ 2 g U₂ ∧ g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧
      fderiv ℝ (fderiv ℝ g) 0 = fderiv ℝ (fderiv ℝ f) 0 ∧
      Set.BijOn (fun s => s - τ (f s)) U₁ U₂ ∧ (∀ s ∈ U₁, g (s - τ (f s)) = f s) ∧
      shear τ '' ((fun s => ((1 : ℝ), s, f s)) '' U₁) = (fun u => ((1 : ℝ), u, g u)) '' U₂ ∧
      ∀ a ∈ U₁, ∃ L : N ≃L[ℝ] N, ∀ v, piQ g (a - τ (f a)) (shear τ v) = L (piQ f a v) := by
  classical
  set σ : S → S := fun s => s - τ (f s) with hσdef
  have hfa : ContDiffAt ℝ 2 f 0 := hf.contDiffAt (hU.mem_nhds hU0)
  have hσU : ContDiffOn ℝ 2 σ U := contDiffOn_id.sub (τ.contDiff.comp_contDiffOn hf)
  have hσ0 : ContDiffAt ℝ 2 σ 0 := hσU.contDiffAt (hU.mem_nhds hU0)
  have hσd : ∀ a ∈ U, HasFDerivAt σ (fderiv ℝ σ a) a := fun a ha =>
    ((hσU.contDiffAt (hU.mem_nhds ha)).differentiableAt (by norm_num)).hasFDerivAt
  have hfd : ∀ a ∈ U, HasFDerivAt f (fderiv ℝ f a) a := fun a ha =>
    ((hf.contDiffAt (hU.mem_nhds ha)).differentiableAt (by norm_num)).hasFDerivAt
  have hσfd : ∀ a ∈ U, fderiv ℝ σ a = ContinuousLinearMap.id ℝ S - τ.comp (fderiv ℝ f a) := by
    intro a ha
    exact ((hasFDerivAt_id a).sub (τ.hasFDerivAt.comp a (hfd a ha))).fderiv
  have hσ'0 : HasFDerivAt σ ((ContinuousLinearEquiv.refl ℝ S : S ≃L[ℝ] S) : S →L[ℝ] S) 0 := by
    have := hσd 0 hU0
    rwa [hσfd 0 hU0, hDf, ContinuousLinearMap.comp_zero, sub_zero] at this
  have hσ00 : σ 0 = 0 := by simp [hσdef, hf0]
  let e := hσ0.toOpenPartialHomeomorph σ hσ'0 (by norm_num)
  have he : (e : S → S) = σ := hσ0.toOpenPartialHomeomorph_coe hσ'0 (by norm_num)
  have he0 : (0 : S) ∈ e.source := hσ0.mem_toOpenPartialHomeomorph_source hσ'0 (by norm_num)
  -- the good set: inside the source, inside `U`, invertible derivative
  set W : Set S := e.source ∩ (U ∩ fderiv ℝ σ ⁻¹'
    Set.range ((↑) : (S ≃L[ℝ] S) → S →L[ℝ] S)) with hWdef
  have hWo : IsOpen W := e.open_source.inter
    ((hσU.continuousOn_fderiv_of_isOpen hU (by norm_num)).isOpen_inter_preimage hU
      ContinuousLinearEquiv.isOpen)
  have hW0 : (0 : S) ∈ W := ⟨he0, hU0, ⟨ContinuousLinearEquiv.refl ℝ S, hσ'0.fderiv.symm⟩⟩
  have hWs : W ⊆ e.source := Set.inter_subset_left
  have hWU : W ⊆ U := fun a ha => ha.2.1
  set U₂ : Set S := e '' W with hU₂
  have hU₂eq : U₂ = e.target ∩ e.symm ⁻¹' W := e.image_eq_target_inter_inv_preimage hWs
  have hU₂o : IsOpen U₂ := by rw [hU₂eq]; exact e.isOpen_inter_preimage_symm hWo
  have hU₂0 : (0 : S) ∈ U₂ := ⟨0, hW0, by rw [he, hσ00]⟩
  set g : S → N := fun u => f (e.symm u) with hgdef
  have hgσ : ∀ a ∈ W, g (σ a) = f a := by
    intro a ha
    simp only [hgdef, ← he, e.left_inv (hWs ha)]
  have hsymm_mem : ∀ u ∈ U₂, e.symm u ∈ W ∧ u ∈ e.target := by
    intro u hu
    rw [hU₂eq] at hu
    exact ⟨hu.2, hu.1⟩
  -- smoothness of the inverse
  have hψ : ∀ u ∈ U₂, ContDiffAt ℝ 2 e.symm u ∧
      HasFDerivAt e.symm ((fderiv ℝ σ (e.symm u)).inverse) u := by
    intro u hu
    obtain ⟨hW, ht⟩ := hsymm_mem u hu
    obtain ⟨φ, hφ⟩ := hW.2.2
    have hd : HasFDerivAt e (φ : S →L[ℝ] S) (e.symm u) := by
      rw [he, hφ]; exact hσd _ (hWU hW)
    have hc : ContDiffAt ℝ 2 e (e.symm u) := by
      rw [he]; exact hσU.contDiffAt (hU.mem_nhds (hWU hW))
    refine ⟨e.contDiffAt_symm ht hd hc, ?_⟩
    rw [← hφ, ContinuousLinearMap.inverse_equiv]
    exact e.hasFDerivAt_symm ht hd
  have hgc : ContDiffOn ℝ 2 g U₂ := by
    intro u hu
    obtain ⟨hW, -⟩ := hsymm_mem u hu
    exact ((hf.contDiffAt (hU.mem_nhds (hWU hW))).comp u (hψ u hu).1).contDiffWithinAt
  have hsymm0 : e.symm 0 = 0 := by
    have := e.left_inv he0
    rwa [he, hσ00] at this
  have hψ0 : HasFDerivAt e.symm (ContinuousLinearMap.id ℝ S) 0 := by
    have := (hψ 0 hU₂0).2
    rwa [hsymm0, hσ'0.fderiv, ContinuousLinearEquiv.coe_refl,
      show ((ContinuousLinearMap.id ℝ S).inverse) = ContinuousLinearMap.id ℝ S from by
        rw [← ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.inverse_equiv]; rfl] at this
  have hg0 : g 0 = 0 := by simp [hgdef, hsymm0, hf0]
  -- first derivative of `g` near `0`
  have hgd : ∀ u ∈ U₂, fderiv ℝ g u = (fderiv ℝ f (e.symm u)).comp (fderiv ℝ e.symm u) := by
    intro u hu
    obtain ⟨hW, -⟩ := hsymm_mem u hu
    exact ((hfd _ (hWU hW)).comp u ((hψ u hu).1.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hDg : fderiv ℝ g 0 = 0 := by
    rw [hgd 0 hU₂0, hsymm0, hDf, ContinuousLinearMap.zero_comp]
  -- second derivative of `g` at `0`
  have hD2 : fderiv ℝ (fderiv ℝ g) 0 = fderiv ℝ (fderiv ℝ f) 0 := by
    have h1 : HasFDerivAt (fun u => fderiv ℝ f (e.symm u))
        ((fderiv ℝ (fderiv ℝ f) 0).comp (ContinuousLinearMap.id ℝ S)) 0 := by
      have := ProjectiveFaces.Graph.hasFDerivAt_fderiv_of_contDiffAt hfa
      have h' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) 0) (e.symm 0) := by
        rw [hsymm0]; exact this
      exact h'.comp 0 hψ0
    have h2 : HasFDerivAt (fun u => fderiv ℝ e.symm u) (fderiv ℝ (fderiv ℝ e.symm) 0) 0 :=
      ProjectiveFaces.Graph.hasFDerivAt_fderiv_of_contDiffAt (hψ 0 hU₂0).1
    have h3 := h1.clm_comp h2
    have h4 : HasFDerivAt (fderiv ℝ g) _ 0 :=
      h3.congr_of_eventuallyEq (Filter.eventually_of_mem (hU₂o.mem_nhds hU₂0) hgd)
    rw [h4.fderiv]
    ext b c
    simp [hsymm0, hDf, hψ0.fderiv]
  refine ⟨W, U₂, g, hWU, hWo, hW0, hU₂o, hU₂0, hgc, hg0, hDg, hD2, ?_, ?_, ?_, ?_⟩
  · rw [hU₂, he]
    exact (e.injOn.mono hWs |>.congr (fun a _ => by rw [he])).bijOn_image
  · exact hgσ
  · ext ⟨w, u, H⟩
    simp only [Set.mem_image, shear_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, h1, h2, h3⟩
      refine ⟨σ a, ⟨a, ha, by rw [he]⟩, h1, h2, ?_⟩
      rw [hgσ a ha]; exact h3
    · rintro ⟨_, ⟨a, ha, rfl⟩, h1, h2, h3⟩
      refine ⟨_, ⟨a, ha, rfl⟩, h1, ?_, ?_⟩
      · rw [← h2, he]
      · rw [← h3, he, hgσ a ha]
  · intro a ha
    have hσa : σ a ∈ U₂ := ⟨a, ha, by rw [he]⟩
    have hgdiff : HasFDerivAt g (fderiv ℝ g (σ a)) (σ a) :=
      ((hgc.contDiffAt (hU₂o.mem_nhds hσa)).differentiableAt (by norm_num)).hasFDerivAt
    have hcomp : fderiv ℝ f a = (fderiv ℝ g (σ a)).comp (fderiv ℝ σ a) := by
      have h1 : HasFDerivAt (g ∘ σ) ((fderiv ℝ g (σ a)).comp (fderiv ℝ σ a)) a :=
        hgdiff.comp a (hσd a (hWU ha))
      have h2 : HasFDerivAt f ((fderiv ℝ g (σ a)).comp (fderiv ℝ σ a)) a :=
        h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hWo.mem_nhds ha)
          (fun x hx => (hgσ x hx).symm))
      exact h2.fderiv
    have hBA : ∀ y, fderiv ℝ g (a - τ (f a)) (y - τ (fderiv ℝ f a y)) = fderiv ℝ f a y := by
      intro y
      conv_rhs => rw [hcomp, hσfd a (hWU ha)]
      simp [hσdef]
    obtain ⟨L, hL⟩ := exists_equiv_add_comp (fderiv ℝ f a) (fderiv ℝ g (a - τ (f a))) τ hBA
    refine ⟨L, fun v => ?_⟩
    rw [hL, piQ_shear f g τ a (hgσ a ha) hBA v]

/-- **The first shear** (paper, proof of Lemma 6.5, end of the second paragraph). Under the
hypotheses of `finiteQuadric` there are a linear map `τ : N → S` and a sheared graph `g` as in
`shearGraph` such that every point `(w, s, H)` of the sheared set `shear τ '' P` satisfies
`det H = 0` and `H♯ s = 0`; the shear fixes the centre `(1, 0, 0)`. -/
theorem firstShear [Nontrivial C] [FiniteDimensional ℝ S] [FiniteDimensional ℝ N]
    (γ : S ≃ₗ[ℝ] C × C) (h : N ≃ₗ[ℝ] Herm2 C) {f : S → N} {U : Set S} (hU : IsOpen U)
    (hU0 : (0 : S) ∈ U) (hf : ContDiffOn ℝ 2 f U) (hf0 : f 0 = 0) (hDf : fderiv ℝ f 0 = 0)
    (hJ : ∀ s t, fderiv ℝ (fderiv ℝ f) 0 s t = (2 : ℝ) • h.symm (Jpair (γ s) (γ t)))
    {P : Set (ℝ × S × N)} (hgraph : ∀ s ∈ U, ((1 : ℝ), s, f s) ∈ P)
    (hQ : ∀ a ∈ U, ∃ Q : N →L[ℝ] N →L[ℝ] ℝ, (∀ x y, Q x y = Q y x) ∧ Q ≠ 0 ∧
      ∀ v ∈ P, Q (piQ f a v) (piQ f a v) = 0) :
    ∃ τ : N →L[ℝ] S,
      (∀ v ∈ shear τ '' P, det (h v.2.2) = 0 ∧ act (sharp (h v.2.2)) (γ v.2.1) = 0) ∧
      shear τ ((1 : ℝ), (0 : S), (0 : N)) = (1, 0, 0) ∧
      ∃ (U₁ U₂ : Set S) (g : S → N), U₁ ⊆ U ∧ IsOpen U₁ ∧ (0 : S) ∈ U₁ ∧ IsOpen U₂ ∧
        (0 : S) ∈ U₂ ∧ ContDiffOn ℝ 2 g U₂ ∧ g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧
        fderiv ℝ (fderiv ℝ g) 0 = fderiv ℝ (fderiv ℝ f) 0 ∧
        Set.BijOn (fun s => s - τ (f s)) U₁ U₂ ∧ (∀ s ∈ U₁, g (s - τ (f s)) = f s) ∧
        shear τ '' ((fun s => ((1 : ℝ), s, f s)) '' U₁) = (fun u => ((1 : ℝ), u, g u)) '' U₂ ∧
        ∀ a ∈ U₁, ∃ L : N ≃L[ℝ] N, ∀ v, piQ g (a - τ (f a)) (shear τ v) = L (piQ f a v) := by
  obtain ⟨τ, hτ⟩ := liftedNull γ h hU hU0 hf hf0 hDf hJ hgraph hQ
  refine ⟨τ, ?_, shear_centre τ, shearGraph hU hU0 hf hf0 hDf τ⟩
  rintro _ ⟨v, hv, rfl⟩
  simpa using hτ v hv

end ProjectiveFaces.Quadric
