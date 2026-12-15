module

public import ProjectiveFaces.Reduction.Nearby
public import ProjectiveFaces.Symbol.Construct
public import ProjectiveFaces.Regularity

/-!
# Smoothness of a graph whose Hessians have type `D`

Let `f` be a `C²` map on an open set `Ω ∋ 0` of `ℝ^m` whose Hessian has type `D` at every point
(`dim D ≥ 2`). Split `ℝ^b = W ⊕ W'` with `W` the span of the values of `D²f(0)`. Near `0` the first
component of `D²f` has model type and the second factors through it (`Reduction.Nearby`), so the
Hessian solves the tensor system of `Symbol.tensorSystem`, whose symbol is injective on rank-one
tensors. After transport to Euclidean coordinates the regularity lemma
(`Regularity.injectiveEllipticSmooth`, Lemma 7.3) makes `f` smooth near `0` (`graphSmooth`).
This is the regularity step in the proof of Lemma 7.4.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Reduction

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm Module Filter CompositionAlgebra
open scoped ContDiff

variable {D : Type*} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D] [Nontrivial D] {d : ℕ}

/-- Model type of the first component and factorization of the second, near `0`. -/
theorem split_nearby (e : CoefEmb D d) (hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) {m b : ℕ}
    {f : U m → U b} {Ω : Set (U m)} (hΩ : IsOpen Ω) (h0 : (0 : U m) ∈ Ω)
    (hf : ContDiffOn ℝ 2 f Ω) (hT : ∀ a ∈ Ω, HessType (fderiv ℝ (fderiv ℝ f) a) d)
    {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] (eW : U b ≃L[ℝ] W × W')
    (hπ0 : Set.InjOn (fun y => (eW y).1) (valueSpan (fderiv ℝ (fderiv ℝ f) 0)))
    (hπs0 : ∀ w : W, ∃ y ∈ valueSpan (fderiv ℝ (fderiv ℝ f) 0), (eW y).1 = w) :
    ∃ Ω₁ ⊆ Ω, IsOpen Ω₁ ∧ (0 : U m) ∈ Ω₁ ∧ ∀ a ∈ Ω₁,
      Symbol.IsModelType D (Symbol.bPart eW (fderiv ℝ (fderiv ℝ f) a)) ∧
      ∃ α : W →L[ℝ] W', ∀ x x', Symbol.cPart eW (fderiv ℝ (fderiv ℝ f) a) x x' =
        α (Symbol.bPart eW (fderiv ℝ (fderiv ℝ f) a) x x') := by
  set π : U b →L[ℝ] W := (ContinuousLinearMap.fst ℝ W W').comp (eW : U b →L[ℝ] W × W')
  set κ : U b →L[ℝ] W' := (ContinuousLinearMap.snd ℝ W W').comp (eW : U b →L[ℝ] W × W')
  obtain ⟨Ω₁, hΩ₁, hΩ₁o, h0₁, hnear⟩ := projection_nearby hd hΩ h0 hf hT π hπ0 hπs0
  refine ⟨Ω₁, hΩ₁, hΩ₁o, h0₁, fun a ha => ⟨?_, ?_⟩⟩
  · obtain ⟨σ, χ, hσ, hσr, hχ, himage, hJ⟩ := hT a (hΩ₁ ha)
    have hc : ContDiffAt ℝ 2 f a := hf.contDiffAt (hΩ.mem_nhds (hΩ₁ ha))
    have hsymm : ∀ u v, fderiv ℝ (fderiv ℝ f) a u v = fderiv ℝ (fderiv ℝ f) a v u := fun u v =>
      (hc.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq u v
    have h := isModelType_of_formData e _ hsymm σ χ hσ hσr hχ hJ π
      (by rw [himage]; exact (hnear a ha).1)
      (fun w => by obtain ⟨y, hy, hw⟩ := (hnear a ha).2 w; exact ⟨y, by rw [himage]; exact hy, hw⟩)
    have heq : Symbol.bPart eW (fderiv ℝ (fderiv ℝ f) a) =
        Symbol.postLL π (fderiv ℝ (fderiv ℝ f) a) := by
      ext x y; rfl
    rw [heq]; exact h
  · obtain ⟨α, hα⟩ := factor_through _ π κ (hnear a ha).1 (hnear a ha).2
    exact ⟨α, fun x x' => hα x x'⟩

/-- Transport of the regularity lemma from Euclidean coordinates to the sup-norm coordinate
spaces `ℝ^m`, `ℝ^b`: if the Hessian of a `C²` map `f` on an open set solves `F = 0` for a smooth
`F` whose symbol is injective on rank-one tensors, then `f` is `C^∞` there. -/
theorem smooth_of_transport {V E G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] {m b : ℕ}
    (φ : V ≃L[ℝ] U m) (ψ : E ≃L[ℝ] U b) (F : (U m →L[ℝ] U m →L[ℝ] U b) → G)
    (𝒱 : Set (U m →L[ℝ] U m →L[ℝ] U b)) (h𝒱 : IsOpen 𝒱) (hFs : ContDiffOn ℝ ∞ F 𝒱)
    {f : U m → U b} {Ω : Set (U m)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    (hmem : ∀ a ∈ Ω, fderiv ℝ (fderiv ℝ f) a ∈ 𝒱)
    (heq : ∀ a ∈ Ω, F (fderiv ℝ (fderiv ℝ f) a) = 0)
    (hsymb : ∀ a ∈ Ω, ∀ ξ : U m →L[ℝ] ℝ, ξ ≠ 0 → Function.Injective fun c : U b =>
      fderiv ℝ F (fderiv ℝ (fderiv ℝ f) a) (ξ.smulRight (ξ.smulRight c))) :
    ContDiffOn ℝ ∞ f Ω := by
  let v : V → E := ψ.symm ∘ f ∘ φ
  let Tr := φ.arrowCongr (φ.arrowCongr ψ)
  have hDv : ∀ s, fderiv ℝ v s = (φ.arrowCongr ψ).symm (fderiv ℝ f (φ s)) := by
    intro s
    simp only [v, ← Function.comp_assoc, ContinuousLinearEquiv.comp_right_fderiv,
      ContinuousLinearEquiv.comp_fderiv]
    ext x; simp [ContinuousLinearEquiv.arrowCongr]
  have hD2v : ∀ s, Tr (fderiv ℝ (fderiv ℝ v) s) = fderiv ℝ (fderiv ℝ f) (φ s) := by
    intro s
    have : fderiv ℝ v = (φ.arrowCongr ψ).symm ∘ fderiv ℝ f ∘ φ := funext hDv
    rw [this, ← Function.comp_assoc, ContinuousLinearEquiv.comp_right_fderiv,
      ContinuousLinearEquiv.comp_fderiv]
    ext x y
    simp [Tr, ContinuousLinearEquiv.arrowCongr]
  set Ω' := φ ⁻¹' Ω
  have hΩ'o : IsOpen Ω' := hΩ.preimage φ.continuous
  have hv2 : ContDiffOn ℝ 2 v Ω' :=
    ψ.symm.contDiff.comp_contDiffOn (hf.comp φ.contDiff.contDiffOn fun s (hs : s ∈ Ω') => hs)
  let F' : V × (V →L[ℝ] V →L[ℝ] E) → G := fun z => F (Tr z.2)
  have hTr : ContDiff ℝ ∞ (fun X : V →L[ℝ] V →L[ℝ] E => Tr X) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] E)
      (F := U m →L[ℝ] U m →L[ℝ] U b) (Tr : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] _)
  have hTrd : ∀ X, HasFDerivAt (fun X : V →L[ℝ] V →L[ℝ] E => Tr X)
      (Tr : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] _) X := fun X =>
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] E)
      (F := U m →L[ℝ] U m →L[ℝ] U b) (f := (Tr : (V →L[ℝ] V →L[ℝ] E) →L[ℝ] _))
  have hU' : IsOpen ((fun z : V × (V →L[ℝ] V →L[ℝ] E) => Tr z.2) ⁻¹' 𝒱) :=
    h𝒱.preimage (Tr.continuous.comp continuous_snd)
  have hF' : ContDiffOn ℝ ∞ F' ((fun z : V × (V →L[ℝ] V →L[ℝ] E) => Tr z.2) ⁻¹' 𝒱) :=
    hFs.comp (hTr.comp contDiff_snd).contDiffOn (Set.mapsTo_preimage _ _)
  have hsmooth : ContDiffOn ℝ ∞ v Ω' := by
    refine Regularity.injectiveEllipticSmooth (F := F') hΩ'o hv2
      ⟨_, hU', fun s hs => ?_, hF'⟩ (fun s hs => ?_) (fun s hs => ?_)
    · show Tr (fderiv ℝ (fderiv ℝ v) s) ∈ 𝒱
      rw [hD2v]; exact hmem _ hs
    · show F (Tr (fderiv ℝ (fderiv ℝ v) s)) = 0
      rw [hD2v]; exact heq _ hs
    · intro ξ hξ
      have hinj := hsymb (φ s) hs (ξ.comp (φ.symm : U m →L[ℝ] V)) (by
        intro h0'
        apply hξ
        ext x
        have := congrArg (fun g => g (φ x)) h0'
        simpa using this)
      have hz := hD2v s
      have hdiff : DifferentiableAt ℝ F (Tr (fderiv ℝ (fderiv ℝ v) s)) := by
        rw [hz]
        exact (hFs.contDiffAt (h𝒱.mem_nhds (hmem _ hs))).differentiableAt (by simp)
      have hchain : ∀ Y, fderiv ℝ F' (s, fderiv ℝ (fderiv ℝ v) s) (0, Y) =
          fderiv ℝ F (fderiv ℝ (fderiv ℝ f) (φ s)) (Tr Y) := by
        intro Y
        have hz' : (s, fderiv ℝ (fderiv ℝ v) s) ∈
            (fun z : V × (V →L[ℝ] V →L[ℝ] E) => Tr z.2) ⁻¹' 𝒱 := by
          show Tr (fderiv ℝ (fderiv ℝ v) s) ∈ 𝒱
          rw [hz]; exact hmem _ hs
        have hF'd : DifferentiableAt ℝ F' (s, fderiv ℝ (fderiv ℝ v) s) :=
          (hF'.contDiffAt (hU'.mem_nhds hz')).differentiableAt (by simp)
        have e1 := Symbol.hasDerivAt_line (D := ((0 : V), Y)) hF'd
        have e2 := Symbol.hasDerivAt_line (D := Tr Y) hdiff
        have hfun : (fun t : ℝ => F' ((s, fderiv ℝ (fderiv ℝ v) s) + t • ((0 : V), Y))) =
            fun t : ℝ => F (Tr (fderiv ℝ (fderiv ℝ v) s) + t • Tr Y) := by
          funext t; simp [F', map_add, map_smul]
        rw [hfun] at e1
        rw [e1.unique e2, hz]
      intro c c' hcc
      simp only [hchain] at hcc
      have hT1 : ∀ c, Tr (ξ.smulRight (ξ.smulRight c)) =
          (ξ.comp (φ.symm : U m →L[ℝ] V)).smulRight
            ((ξ.comp (φ.symm : U m →L[ℝ] V)).smulRight (ψ c)) := by
        intro c; ext x y; simp [Tr, ContinuousLinearEquiv.arrowCongr, map_smul]
      rw [hT1, hT1] at hcc
      exact ψ.injective (hinj hcc)
  have : f = ψ ∘ v ∘ φ.symm := by funext x; simp [v]
  rw [this]
  exact ψ.contDiff.comp_contDiffOn (hsmooth.comp φ.symm.contDiff.contDiffOn
    fun x hx => by simpa [Ω'] using hx)

/-- **Regularity step of Lemma 7.4.** A `C²` map on an open set `Ω ∋ 0` of `ℝ^m` whose Hessian
has type `D` (`dim D ≥ 2`) at every point is `C^∞` near `0`. -/
theorem graphSmooth (e : CoefEmb D d) (hD : 2 ≤ finrank ℝ D)
    (hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) {m b : ℕ} {f : U m → U b} {Ω : Set (U m)}
    (hΩ : IsOpen Ω) (h0 : (0 : U m) ∈ Ω) (hf : ContDiffOn ℝ 2 f Ω)
    (hT : ∀ a ∈ Ω, HessType (fderiv ℝ (fderiv ℝ f) a) d) :
    ∃ Ω₂ ⊆ Ω, IsOpen Ω₂ ∧ (0 : U m) ∈ Ω₂ ∧ ContDiffOn ℝ ∞ f Ω₂ := by
  set H := fun a => fderiv ℝ (fderiv ℝ f) a with hH
  -- the splitting `ℝ^b = W ⊕ W'`
  set N₀ := valueSpan (H 0)
  obtain ⟨N', hc⟩ := Submodule.exists_isCompl N₀
  let eW : U b ≃L[ℝ] N₀ × N' :=
    (Submodule.prodEquivOfIsCompl N₀ N' hc).symm.toContinuousLinearEquiv
  have heW : ∀ y, (eW y).1 = N₀.projectionOnto N' hc y := fun y => by
    simp [eW, Submodule.prodEquivOfIsCompl_symm_apply]
  have hπ0 : Set.InjOn (fun y => (eW y).1) (valueSpan (H 0)) := by
    intro x hx y hy hxy
    simp only [heW] at hxy
    rw [show x = ((⟨x, hx⟩ : N₀) : U b) from rfl, show y = ((⟨y, hy⟩ : N₀) : U b) from rfl,
      Submodule.projectionOnto_apply_left, Submodule.projectionOnto_apply_left] at hxy
    exact congrArg Subtype.val hxy
  have hπs0 : ∀ w : N₀, ∃ y ∈ valueSpan (H 0), (eW y).1 = w := fun w =>
    ⟨w, w.2, by rw [heW, Submodule.projectionOnto_apply_left]⟩
  obtain ⟨Ω₁, hΩ₁, hΩ₁o, h0₁, hsplit⟩ := split_nearby e hd hΩ h0 hf hT eW hπ0 hπs0
  -- the tensor system near `B₀`
  obtain ⟨𝒰, n, F, h𝒰o, hB₀, hFs, hFp⟩ := Symbol.tensorSystem hD eW (Symbol.bPart eW (H 0))
    (hsplit 0 h0₁).1
  have hHc : ContinuousOn H Ω :=
    ((hf.fderiv_of_isOpen (m := 1) hΩ (by norm_num)).fderiv_of_isOpen (m := 0) hΩ
      (by norm_num)).continuousOn
  set Ω₂ := Ω₁ ∩ (fun a => Symbol.bPart eW (H a)) ⁻¹' 𝒰
  have hΩ₂o : IsOpen Ω₂ :=
    ((Symbol.bPart eW).continuous.comp_continuousOn (hHc.mono hΩ₁)).isOpen_inter_preimage
      hΩ₁o h𝒰o
  refine ⟨Ω₂, fun a ha => hΩ₁ ha.1, hΩ₂o, ⟨h0₁, hB₀⟩, ?_⟩
  refine smooth_of_transport (EuclideanSpace.equiv (Fin m) ℝ) (EuclideanSpace.equiv (Fin b) ℝ)
    F (Symbol.bPart eW ⁻¹' 𝒰) (h𝒰o.preimage (Symbol.bPart eW).continuous) hFs hΩ₂o
    (hf.mono fun a ha => hΩ₁ ha.1) (fun a ha => ha.2) (fun a ha => ?_) (fun a ha => ?_)
  · obtain ⟨hmod, α, hα⟩ := hsplit a ha.1
    exact (hFp _ ha.2 hmod ⟨α, hα⟩).1
  · obtain ⟨hmod, α, hα⟩ := hsplit a ha.1
    exact (hFp _ ha.2 hmod ⟨α, hα⟩).2

end ProjectiveFaces.Reduction
