module

public import ProjectiveFaces.Canonical
public import ProjectiveFaces.Reduction.Alpha
public import ProjectiveFaces.Reduction.Constant

/-!
# The reduction lemma near one point

The local half of the reduction lemma (Lemma 7.4). Let `M ⊆ ℝ^N` be an embedded `C²`
submanifold of dimension `m` whose second fundamental form has type `D` (`d = 2, 4, 8`) on the
first normal space at every point. Then near each point `p`:

* `M` is a `C^∞` graph (`localSmooth`);
* there are an open set `O ∋ p` and an affine subspace `L` of dimension `3d + 2` containing
  `M ∩ O`, and `L` is contained in the affine span of every relatively open subset of `M` that
  meets `O` (`localAffine`).

Proof (paper, Lemma 7.4): write `M` near `p` as a graph `(f, g)` over the tangent space with the
first normal space at `p` split off. The first normal spaces have constant dimension `d + 2`, so
the projection onto it stays injective nearby, the first component has model type and the second
is `α ∘ B`. The tensor system of the symbol computation and the regularity lemma (Lemma 7.3) make
both smooth; differentiating `C = α B` gives `Dα = 0` (`constantFactor`), so `g = α f`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Reduction

open ProjectiveFacesTargets ProjectiveFaces.Scalar CompositionAlgebra Module
open scoped ContDiff Quaternion

/-- The local conclusion at one point: an open set `O ∋ p`, an affine subspace `L` of dimension
`3d + 2` containing `M ∩ O`, contained in the affine span of `O' ∩ M` for every open `O'`
meeting `M ∩ O`. -/
def LocalAffine {N : ℕ} (M : Set (U N)) (p : U N) (d : ℕ) : Prop :=
  ∃ O : Set (U N), IsOpen O ∧ p ∈ O ∧ ∃ L : AffineSubspace ℝ (U N),
    Module.finrank ℝ L.direction = 3 * d + 2 ∧ M ∩ O ⊆ L ∧
      ∀ O' : Set (U N), IsOpen O' → (O' ∩ (M ∩ O)).Nonempty → L ≤ affineSpan ℝ (O' ∩ M)

/-- Shrinking the base of a local graph to an open subset containing `0`. -/
theorem IsGraphAt.restrict {N m b : ℕ} {j : WithTop ℕ∞} {M : Set (U N)} {p : U N}
    {A : U N ≃L[ℝ] U m × U b} {Ω Ω₂ : Set (U m)} {f : U m → U b} {W : Set (U N)}
    (h : IsGraphAt 2 M p A Ω f W) (hΩ₂ : Ω₂ ⊆ Ω) (hΩ₂o : IsOpen Ω₂) (h0 : (0 : U m) ∈ Ω₂)
    (hf : ContDiffOn ℝ j f Ω₂) :
    IsGraphAt j M p A Ω₂ f (W ∩ ProjectiveFaces.Graph.graphCoord p A ⁻¹' Ω₂) := by
  obtain ⟨-, -, -, hf0, hDf0, hWo, hpW, hMW⟩ := h
  have hc : Continuous (ProjectiveFaces.Graph.graphCoord p A) := by
    unfold ProjectiveFaces.Graph.graphCoord
    fun_prop
  refine ⟨hΩ₂o, h0, hf, hf0, hDf0, hWo.inter (hΩ₂o.preimage hc), ⟨hpW, ?_⟩, ?_⟩
  · simpa [ProjectiveFaces.Graph.graphCoord] using h0
  · ext x
    constructor
    · rintro ⟨hxM, hxW, hxc⟩
      obtain ⟨s, -, rfl⟩ : x ∈ (fun s => p + A.symm (s, f s)) '' Ω := by
        rw [← hMW]; exact ⟨hxM, hxW⟩
      refine ⟨s, ?_, rfl⟩
      have := ProjectiveFaces.Graph.graphCoord_param p A f s
      simp only [ProjectiveFaces.Graph.graphParam] at this
      rw [Set.mem_preimage, this] at hxc
      exact hxc
    · rintro ⟨s, hs, rfl⟩
      have hmem : p + A.symm (s, f s) ∈ M ∩ W := by rw [hMW]; exact ⟨s, hΩ₂ hs, rfl⟩
      refine ⟨hmem.1, hmem.2, ?_⟩
      have := ProjectiveFaces.Graph.graphCoord_param p A f s
      simp only [ProjectiveFaces.Graph.graphParam] at this
      rw [Set.mem_preimage, this]; exact hs

/-- Local smoothness for a fixed coefficient algebra. -/
theorem localSmooth_of_emb {D : Type*} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D]
    [SMulCommClass ℝ D D] [CompositionAlgebra D] [Nontrivial D] {d : ℕ} (e : CoefEmb D d)
    (hd : d = 2 ∨ d = 4 ∨ d = 8) {N : ℕ} {M : Set (U N)} (m : ℕ)
    (hM : Embedded 2 M m) (htype : ∀ p ∈ M, SecondFormType M p d) {p : U N} (hp : p ∈ M) :
    ∃ (b : ℕ) (f : U m → U b), GraphAt ∞ M p m b f := by
  have hd' : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 := by omega
  have hD : 2 ≤ finrank ℝ D := by rw [finrank_of_coefEmb e hd']; omega
  obtain ⟨b, f, A, Ω, W, h⟩ := hM p hp
  have hT := fun a (ha : a ∈ Ω) => hessType_of_graph h htype ha
  obtain ⟨Ω₂, hΩ₂, hΩ₂o, h0, hsm⟩ := graphSmooth e hD hd' h.1 h.2.1 h.2.2.1 hT
  exact ⟨b, f, A, Ω₂, _, IsGraphAt.restrict h hΩ₂ hΩ₂o h0 hsm⟩

/-- **Lemma 7.4, local smoothness.** Under the type hypothesis at every point, `M` is a `C^∞`
graph near each of its points. -/
theorem localSmooth {N : ℕ} {M : Set (U N)} (d : ℕ) (hd : d = 2 ∨ d = 4 ∨ d = 8) (m : ℕ)
    (hM : Embedded 2 M m) (htype : ∀ p ∈ M, SecondFormType M p d) {p : U N} (hp : p ∈ M) :
    ∃ (b : ℕ) (f : U m → U b), GraphAt ∞ M p m b f := by
  rcases hd with rfl | rfl | rfl
  · exact localSmooth_of_emb embComplex (by norm_num) m hM htype hp
  · exact localSmooth_of_emb embQuat (by norm_num) m hM htype hp
  · exact localSmooth_of_emb embOct (by norm_num) m hM htype hp

/-- Local affine span for a fixed coefficient algebra. -/
theorem localAffine_of_emb {D : Type*} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D]
    [SMulCommClass ℝ D D] [CompositionAlgebra D] [Nontrivial D] {d : ℕ} (e : CoefEmb D d)
    (hd : d = 2 ∨ d = 4 ∨ d = 8) {N : ℕ} {M : Set (U N)} (m : ℕ)
    (hM : Embedded 2 M m) (htype : ∀ p ∈ M, SecondFormType M p d) {p : U N} (hp : p ∈ M) :
    LocalAffine M p d := by
  have hd' : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 := by omega
  have hD : 2 ≤ finrank ℝ D := by rw [finrank_of_coefEmb e hd']; omega
  obtain ⟨b, f, A, Ω, W, h⟩ := hM p hp
  have hT := fun a (ha : a ∈ Ω) => hessType_of_graph h htype ha
  obtain ⟨Ω₂, hΩ₂, hΩ₂o, h0₂, hsm⟩ := graphSmooth e hD hd' h.1 h.2.1 h.2.2.1 hT
  obtain ⟨Ω₃, hΩ₃, hΩ₃o, h0₃, S, hS, hfS, hvS⟩ := graphLinear e hD hd' hΩ₂o h0₂ hsm
    (fun a ha => hT a (hΩ₂ ha)) h.2.2.2.1 h.2.2.2.2.1
  have hΩ₃Ω : Ω₃ ⊆ Ω := fun s hs => hΩ₂ (hΩ₃ hs)
  have hsm3 : ContDiffOn ℝ ∞ f Ω₃ := hsm.mono hΩ₃
  -- `m = 2d`
  have : FiniteDimensional ℝ D := Module.finite_of_finrank_pos (by omega)
  have hm : m = 2 * d := by
    obtain ⟨σ, χ, hσ, hσr, -, -, -⟩ := hT 0 h.2.1
    have hcol : ∀ s, σ s ∈ Col 2 d := fun s => hσr ▸ Set.mem_range_self s
    have := (LinearEquiv.ofBijective _ (colCoords_bijective e σ hcol hσ hσr)).finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_prod, finrank_of_coefEmb e hd'] at this
    omega
  -- the affine space
  let ι : (U m × S) →ₗ[ℝ] U N :=
    (A.symm : U m × U b →ₗ[ℝ] U N).comp (LinearMap.prodMap LinearMap.id S.subtype)
  have hι : Function.Injective ι := by
    intro x y hxy
    have h1 := A.symm.injective hxy
    simp only [LinearMap.prodMap_apply, LinearMap.id_apply, Submodule.subtype_apply,
      Prod.mk.injEq] at h1
    exact Prod.ext h1.1 (Subtype.ext h1.2)
  let Ldir := LinearMap.range ι
  have hLdim : finrank ℝ Ldir = 3 * d + 2 := by
    rw [LinearMap.finrank_range_of_inj hι, Module.finrank_prod, Module.finrank_fin_fun, hS, hm]
    ring
  have hmemL : ∀ s, ∀ k ∈ S, A.symm (s, k) ∈ Ldir := fun s k hk => ⟨(s, ⟨k, hk⟩), rfl⟩
  let L := AffineSubspace.mk' p Ldir
  have hG := IsGraphAt.restrict h hΩ₃Ω hΩ₃o h0₃ (hsm3.of_le (by simp) : ContDiffOn ℝ 2 f Ω₃)
  refine ⟨W ∩ ProjectiveFaces.Graph.graphCoord p A ⁻¹' Ω₃, hG.2.2.2.2.2.1, hG.2.2.2.2.2.2.1,
    L, by rw [AffineSubspace.direction_mk']; exact hLdim, ?_, ?_⟩
  · rw [hG.2.2.2.2.2.2.2]
    rintro _ ⟨s, hs, rfl⟩
    show p + A.symm (s, f s) ∈ L
    rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
    exact hmemL s (f s) (hfS s hs)
  · rintro O' hO' ⟨q, hqO', hqMO⟩
    rw [hG.2.2.2.2.2.2.2] at hqMO
    obtain ⟨a, ha, rfl⟩ := hqMO
    set Δ := vectorSpan ℝ (O' ∩ M)
    set param := fun s => p + A.symm (s, f s)
    have hpar_mem : ∀ s ∈ Ω₃, param s ∈ M := fun s hs => by
      have : param s ∈ M ∩ (W ∩ ProjectiveFaces.Graph.graphCoord p A ⁻¹' Ω₃) := by
        rw [hG.2.2.2.2.2.2.2]; exact ⟨s, hs, rfl⟩
      exact this.1
    have hfd : ∀ s ∈ Ω₃, HasFDerivAt f (fderiv ℝ f s) s := fun s hs =>
      ((hsm3.contDiffAt (hΩ₃o.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt
    have hDfd : ∀ s ∈ Ω₃, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) s) s := fun s hs =>
      (((hsm3.fderiv_of_isOpen hΩ₃o (m := ∞) (by simp)).contDiffAt
        (hΩ₃o.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt
    -- the open set of parameters landing in `O'`
    have hcont : ContinuousOn param Ω₃ := by
      have : ContinuousOn f Ω₃ := hsm3.continuousOn
      exact continuousOn_const.add (A.symm.continuous.comp_continuousOn
        (continuousOn_id.prodMk this))
    set G := Ω₃ ∩ param ⁻¹' O'
    have hGo : IsOpen G := hcont.isOpen_inter_preimage hΩ₃o hO'
    have haG : a ∈ G := ⟨ha, hqO'⟩
    -- first order: `A⁻¹(v, Df(s) v) ∈ Δ` for `s ∈ G`
    have hfirst : ∀ s ∈ G, ∀ v, A.symm (v, fderiv ℝ f s v) ∈ Δ := by
      intro s hs v
      have hg : HasFDerivAt (fun t => param t - param a)
          ((A.symm : U m × U b →L[ℝ] U N).comp
            ((ContinuousLinearMap.id ℝ (U m)).prod (fderiv ℝ f s))) s := by
        have h1 := ((hasFDerivAt_id s).prodMk (hfd s hs.1))
        have h2 := (A.symm.hasFDerivAt.comp s h1).const_add p
        exact h2.sub_const _
      have hev : ∀ᶠ t in nhds s, param t - param a ∈ Δ := by
        filter_upwards [hGo.mem_nhds hs] with t ht
        exact vsub_mem_vectorSpan ℝ ⟨ht.2, hpar_mem t ht.1⟩ ⟨hqO', hpar_mem a ha⟩
      simpa using hasFDerivAt_mem Δ hg hev v
    -- second order: `A⁻¹(0, D²f(a)(w, v)) ∈ Δ`
    have hsecond : ∀ w v, A.symm (0, fderiv ℝ (fderiv ℝ f) a w v) ∈ Δ := by
      intro w v
      have hk : HasFDerivAt (fun t => A.symm (v, fderiv ℝ f t v))
          ((A.symm : U m × U b →L[ℝ] U N).comp ((0 : U m →L[ℝ] U m).prod
            ((fderiv ℝ f a).comp (0 : U m →L[ℝ] U m) +
              (fderiv ℝ (fderiv ℝ f) a).flip v))) a :=
        A.symm.hasFDerivAt.comp a
          ((hasFDerivAt_const v a).prodMk ((hDfd a ha).clm_apply (hasFDerivAt_const v a)))
      have hev : ∀ᶠ t in nhds a, A.symm (v, fderiv ℝ f t v) ∈ Δ := by
        filter_upwards [hGo.mem_nhds haG] with t ht
        exact hfirst t ht v
      simpa using hasFDerivAt_mem Δ hk hev w
    have hvalue : ∀ y ∈ S, A.symm (0, y) ∈ Δ := by
      intro y hy
      rw [← hvS a ha] at hy
      have hle : valueSpan (fderiv ℝ (fderiv ℝ f) a) ≤
          Δ.comap ((A.symm : U m × U b →ₗ[ℝ] U N).comp (LinearMap.inr ℝ (U m) (U b))) := by
        rw [valueSpan, Submodule.span_le]
        rintro _ ⟨uv, rfl⟩
        exact hsecond uv.1 uv.2
      exact hle hy
    have hDfS : ∀ v, fderiv ℝ f a v ∈ S := by
      intro v
      have hev : ∀ᶠ t in nhds a, f t ∈ S := by
        filter_upwards [hΩ₃o.mem_nhds ha] with t ht
        exact hfS t ht
      exact hasFDerivAt_mem S (hfd a ha) hev v
    have hdir : Ldir ≤ Δ := by
      rintro _ ⟨⟨v, k⟩, rfl⟩
      have hsplit : ι (v, k) = A.symm (v, fderiv ℝ f a v) + A.symm (0, (k : U b) - fderiv ℝ f a v) := by
        rw [← map_add]
        simp [ι]
      rw [hsplit]
      exact Δ.add_mem (hfirst a haG v) (hvalue _ (S.sub_mem k.2 (hDfS v)))
    -- conclude
    have hq : param a ∈ affineSpan ℝ (O' ∩ M) := subset_affineSpan ℝ _ ⟨hqO', hpar_mem a ha⟩
    intro y hy
    rw [AffineSubspace.mem_mk'] at hy
    have hqp : param a -ᵥ p ∈ Ldir := by
      show p + A.symm (a, f a) - p ∈ Ldir
      rw [add_sub_cancel_left]; exact hmemL a (f a) (hfS a ha)
    have hyq : y -ᵥ param a ∈ (affineSpan ℝ (O' ∩ M)).direction := by
      rw [direction_affineSpan]
      have : y -ᵥ param a = (y -ᵥ p) - (param a -ᵥ p) := by
        simp [vsub_eq_sub]
      rw [this]
      exact hdir (Ldir.sub_mem hy hqp)
    have := AffineSubspace.vadd_mem_of_mem_direction hyq hq
    simpa using this

/-- **Lemma 7.4, local affine span.** Under the type hypothesis at every point, near each point
`M` lies in an affine subspace of dimension `3d + 2` spanned by every open part. -/
theorem localAffine {N : ℕ} {M : Set (U N)} (d : ℕ) (hd : d = 2 ∨ d = 4 ∨ d = 8) (m : ℕ)
    (hM : Embedded 2 M m) (htype : ∀ p ∈ M, SecondFormType M p d) {p : U N} (hp : p ∈ M) :
    LocalAffine M p d := by
  rcases hd with rfl | rfl | rfl
  · exact localAffine_of_emb embComplex (by norm_num) m hM htype hp
  · exact localAffine_of_emb embQuat (by norm_num) m hM htype hp
  · exact localAffine_of_emb embOct (by norm_num) m hM htype hp

end ProjectiveFaces.Reduction
