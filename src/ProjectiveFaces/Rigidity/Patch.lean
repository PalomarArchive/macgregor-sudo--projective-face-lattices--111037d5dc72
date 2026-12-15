module

public import ProjectiveFaces.Reduction
public import ProjectiveFaces.Chords
public import ProjectiveFaces.TwoCentre

/-!
# Moving quadrics on a patch (proof of Theorem 7.1)

Setting: the extreme points `M` of a compact convex body `K ⊆ ℝ^N` with full affine hull form a
compact connected embedded `C²` manifold whose second fundamental form has type `D`
(`d = 2, 4, 8`) on the first normal space at every point. By the reduction lemma (Lemma 7.4,
`Reduction.smoothReduction`) `N = 3d + 2`, `M` is smooth and every nonempty relatively open part
of `M` spans `ℝ^N`.

Here we produce the cover of `M` by patches required by the two-centre lemma (Lemma 6.5,
`TwoCentre.twoCentre`). Around each point take a smooth local graph `f`. Its Hessian `D²f(a)` has
model type `D` at every base point `a` and its values fill the whole normal space (`b = d + 2`).
The chord lemma (Lemma 7.6, `Chords.chords`) gives a smaller patch on which every projected chord
`f c − f a − Df(a)(c − a)` lies on a line `ℝ D²f(a)(x, x)`. In the chart re-centred at the image of
`a` (`Graph.recentre`) the normal coordinate of a point of the patch is exactly this projected
chord. The determinant form `β`, transported by the model coordinates at `a`, is a nondegenerate
quadratic form on the normal space vanishing on every `D²f(a)(x, x)`, since `det J(s) = 0`;
hence it vanishes on the image of the patch. These are the moving quadrics of the paper's proof.

Reference for the determinant identity: J. C. Baez, *The octonions*, Bull. Amer. Math. Soc. 39
(2002), §3.4 (`det (s s*) = 0` for a column `s` over a normed division algebra).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Rigidity

open ProjectiveFacesTargets ProjectiveFaces.Reduction ProjectiveFaces.Graph
  ProjectiveFaces.TwoCentre ProjectiveFaces.SpinBasic ProjectiveFaces.Symbol ProjectiveFaces.Scalar
  CompositionAlgebra Set Module Filter
open scoped ContDiff _root_.Topology

variable {D : Type*} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D]

/-- `det J(s) = 0` for every column `s ∈ D²`. -/
theorem det_J_eq_zero (s : D × D) : det (J s) = 0 := by
  by_cases hs : s = 0
  · subst hs
    have h0 : J (0 : D × D) = 0 := by
      simp
    rw [h0]
    have := det_smul (C := D) 0 (0 : Herm2 D)
    simpa using this
  · have : Nontrivial D := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      exact hs (Subsingleton.elim _ _)
    exact (det_J_tr_J hs).1

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- **The quadric through a model second fundamental form.** If `B` has model type `D`, the
transported determinant form `Q = β ∘ (h⁻¹ × h⁻¹)` is a nondegenerate symmetric bilinear form on
`W` vanishing on every diagonal value `B(x, x)`. -/
theorem nullForm [FiniteDimensional ℝ W] {B : V →L[ℝ] V →L[ℝ] W} (hB : IsModelType D B) :
    ∃ Q : W →L[ℝ] W →L[ℝ] ℝ, (∀ x y, Q x y = Q y x) ∧ (∀ x, (∀ y, Q x y = 0) → x = 0) ∧
      ∀ v : V, Q (B v v) (B v v) = 0 := by
  obtain ⟨γ, h, hBh⟩ := hB
  refine ⟨betaW h, fun x y => by simp [betaW_apply, beta_symm], ?_, ?_⟩
  · intro x hx
    have : h.symm x = 0 := by
      apply eq_zero_of_beta
      intro n
      have := hx (h n)
      rw [betaW_apply, LinearEquiv.symm_apply_apply, beta_symm] at this
      exact this
    simpa using congrArg h this
  · intro v
    rw [betaW_apply, hBh, LinearEquiv.symm_apply_apply, Jpair_self, beta_self]
    exact det_J_eq_zero _

variable [Nontrivial D] {d : ℕ}

/-- `j ≤ ∞` for a natural smoothness order. -/
theorem natCast_le_infty (j : ℕ) : (j : WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)

/-- `Allowed 3 d` for `d = 2, 4, 8`. -/
theorem allowed_of (hd : d = 2 ∨ d = 4 ∨ d = 8) : Allowed 3 d := by
  rcases hd with rfl | rfl | rfl
  · exact Or.inl ⟨by norm_num, by norm_num⟩
  · exact Or.inl ⟨by norm_num, by norm_num⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- **The model type along a local graph.** In a `C²` local graph of `M` at a point, with `M`
of type `D` everywhere and `N = 3d + 2`, the tangent dimension is `2d`, the normal dimension is
`d + 2`, and at every base point `a` the Hessian `D²f(a)` has model type `D` with values spanning
the whole normal space. -/
theorem modelAlong (e : CoefEmb D d) (hd : d = 2 ∨ d = 4 ∨ d = 8) {N m b : ℕ} {M : Set (U N)}
    {p : U N} {A : U N ≃L[ℝ] U m × U b} {Ω : Set (U m)} {f : U m → U b} {W : Set (U N)}
    (hN : N = 3 * d + 2) (h : IsGraphAt 2 M p A Ω f W) (htype : ∀ q ∈ M, SecondFormType M q d) :
    m = 2 * d ∧ b = d + 2 ∧ ∀ a ∈ Ω, valueSpan (fderiv ℝ (fderiv ℝ f) a) = ⊤ ∧
      IsModelType D (fderiv ℝ (fderiv ℝ f) a) := by
  have hd' : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 := by omega
  obtain ⟨σ0, χ0, hσ0, hσr0, -, -, -⟩ := hessType_of_graph h htype h.2.1
  have hm : m = 2 * d := centreChart_dim (allowed_of hd) σ0 hσ0 hσr0
  have hNmb : N = m + b := by
    have := A.toLinearEquiv.finrank_eq
    simpa using this
  have hb : b = d + 2 := by omega
  refine ⟨hm, hb, fun a ha => ?_⟩
  have hT := hessType_of_graph h htype ha
  have hval : valueSpan (fderiv ℝ (fderiv ℝ f) a) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_valueSpan hd' hT, hb]; simp
  refine ⟨hval, ?_⟩
  obtain ⟨σ, χ, hσ, hσr, hχ, hχr, hJ⟩ := hT
  have hsymm : ∀ u v, fderiv ℝ (fderiv ℝ f) a u v = fderiv ℝ (fderiv ℝ f) a v u :=
    fun u v => (IsGraphAt.contDiffAt h ha).isSymmSndFDerivAt (by simp) u v
  have hmt := isModelType_of_formData e (fderiv ℝ (fderiv ℝ f) a) hsymm σ χ hσ hσr hχ hJ
    (ContinuousLinearMap.id ℝ (U b)) (fun _ _ _ _ hxy => hxy)
    (fun w => ⟨w, by rw [hχr, hval]; exact Submodule.mem_top, rfl⟩)
  have heq : postLL (ContinuousLinearMap.id ℝ (U b)) (fderiv ℝ (fderiv ℝ f) a) =
      fderiv ℝ (fderiv ℝ f) a := by
    ext u v; simp
  rwa [heq] at hmt

/-- The normal coordinate of a point in the re-centred chart is the projected chord. -/
theorem recentre_normal {N m b : ℕ} (x : U N) (A : U N ≃L[ℝ] U m × U b) (f : U m → U b)
    (a c : U m) :
    ((A.trans (shearEquiv (fderiv ℝ f a))) (graphParam x A f c - graphParam x A f a)).2 =
      f c - f a - fderiv ℝ f a (c - a) := by
  have h1 : graphParam x A f c - graphParam x A f a = A.symm (c - a, f c - f a) := by
    simp only [graphParam]
    rw [show ((c - a, f c - f a) : U m × U b) = (c, f c) - (a, f a) from rfl, map_sub]
    abel
  rw [h1, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- **The patch cover.** Under the conclusions of the reduction lemma (`N = 3d + 2`, `M`
smooth, every nonempty relatively open part spans), every point of `M` lies in a patch in the
sense of the two-centre lemma: a relatively open part of `M` carrying a model chart at its centre
and, at every point `q` of it, a nondegenerate quadratic form on the normal space at `q` vanishing
on the image of the patch. -/
theorem patchCover (e : CoefEmb D d) (hd : d = 2 ∨ d = 4 ∨ d = 8) {N : ℕ} {M : Set (U N)}
    (hN : N = 3 * d + 2) (m : ℕ) (hM : Embedded ∞ M m) (htype : ∀ p ∈ M, SecondFormType M p d)
    (hspan : ∀ O : Set (U N), IsOpen O → (O ∩ M).Nonempty → affineSpan ℝ (O ∩ M) = ⊤) :
    ∀ x ∈ M, ∃ P : Set (U N), x ∈ P ∧ IsPatch M P d := by
  intro x hx
  have hd' : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 := by omega
  have hC : 2 ≤ finrank ℝ D := by rw [finrank_of_coefEmb e hd']; omega
  obtain ⟨b, f, A, Ω, W, hG⟩ := hM x hx
  have hG2 : IsGraphAt 2 M x A Ω f W := IsGraphAt.mono hG (natCast_le_infty 2)
  obtain ⟨hm, hb, hmod⟩ := modelAlong e hd hN hG2 htype
  have hfΩ : ContDiffOn ℝ ∞ f Ω := hG.2.2.1
  obtain ⟨Uc, hUo, h0U, hUΩ, hch⟩ :=
    Chords.chords hC hG.1 hfΩ (fun s hs => (hmod s hs).2) hG.2.1
  set O : Set (U N) := W ∩ graphCoord x A ⁻¹' Uc with hOdef
  have hOo : IsOpen O := hG.2.2.2.2.2.1.inter (hUo.preimage (continuous_graphCoord x A))
  have hxO : x ∈ O := ⟨hG.2.2.2.2.2.2.1, by simpa [graphCoord] using h0U⟩
  refine ⟨O ∩ M, ⟨hxO, hx⟩, ⟨O, hOo, rfl⟩, ?_, x, ⟨hxO, hx⟩, ?_, ?_⟩
  · -- every open part spans
    intro O' hO' hne
    have heq : O' ∩ (O ∩ M) = (O' ∩ O) ∩ M := (Set.inter_assoc _ _ _).symm
    rw [heq] at hne ⊢
    exact hspan _ (hO'.inter hOo) hne
  · -- the model chart at the centre
    obtain ⟨σ, χ, hσ, hσr, hχ, hχr, hJ⟩ := hessType_of_graph hG2 htype hG.2.1
    have hval := (hmod 0 hG.2.1).1
    refine ⟨m, b, f, ⟨A, Ω, W, hG2⟩, σ, (1 / 2 : ℝ) • χ, hσ, hσr, ?_, ?_, ?_⟩
    · intro X hX Y hY hXY
      apply hχ hX hY
      have h2 := congrArg (fun z : U b => (2 : ℝ) • z) hXY
      simp only [LinearMap.smul_apply, smul_smul] at h2
      norm_num at h2
      exact h2
    · ext y
      simp only [Set.mem_image, Set.mem_univ, iff_true]
      have hy : (2 : ℝ) • y ∈ χ '' Herm 2 d := by rw [hχr, hval]; exact Submodule.mem_top
      obtain ⟨X, hX, hXy⟩ := hy
      refine ⟨X, hX, ?_⟩
      rw [LinearMap.smul_apply, hXy, smul_smul]; norm_num
    · intro s
      rw [LinearMap.smul_apply, hJ]
      rfl
  · -- the moving quadrics
    have hmem : M ∩ O ∈ 𝓝[M] x := inter_mem_nhdsWithin M (hOo.mem_nhds hxO)
    filter_upwards [hmem] with q hq
    obtain ⟨hqM, hqW, hqU⟩ := hq
    set a := graphCoord x A q with ha_def
    obtain ⟨haΩ, hqa⟩ := IsGraphAt.coord_mem hG hqM hqW
    have hR := recentre (natCast_le_infty 1) hG haΩ
    rw [hqa] at hR
    obtain ⟨Q, hQs, hQn, hQ0⟩ := nullForm (hmod a haΩ).2
    refine ⟨m, b, _, _, _, W, IsGraphAt.mono hR (natCast_le_infty 1), Q, hQs, hQn, ?_⟩
    rintro z ⟨⟨hzW, hzU⟩, hzM⟩
    set c := graphCoord x A z with hc_def
    obtain ⟨-, hzc⟩ := IsGraphAt.coord_mem hG hzM hzW
    obtain ⟨v, -, hv⟩ := hch a hqU c hzU
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hv
    have key : ((A.trans (shearEquiv (fderiv ℝ f a))) (z - q)).2 =
        f c - f a - fderiv ℝ f a (c - a) := by
      have := recentre_normal x A f a c
      rwa [hzc, hqa] at this
    rw [key, ← ht]
    simp [hQ0]

/-- **Theorem 7.1 for a fixed coefficient algebra.** -/
theorem secondForm_of_emb (e : CoefEmb D d) (hd : d = 2 ∨ d = 4 ∨ d = 8) {N : ℕ}
    (K : Set (U N)) (hne : K.Nonempty) (hK : IsCompact K)
    (hcv : Convex ℝ K) (hfull : affineSpan ℝ K = ⊤)
    (m : ℕ) (hMc : IsCompact (Set.extremePoints ℝ K))
    (hMconn : IsConnected (Set.extremePoints ℝ K)) (hM : Embedded 2 (Set.extremePoints ℝ K) m)
    (htype : ∀ p ∈ Set.extremePoints ℝ K, SecondFormType (Set.extremePoints ℝ K) p d) :
    N = 3 * d + 2 ∧ ProjEquiv (Set.extremePoints ℝ K) (Idem 3 d) ∧ AffIsoOn K (St 3 d) := by
  obtain ⟨hN, hMsm, hspan⟩ := smoothReduction K hne hK hcv hfull d hd m hMc hMconn hM htype
  have hcover := patchCover e hd hN m hMsm htype hspan
  obtain ⟨-, -, -, -, -, -, hPE, hAff⟩ :=
    twoCentre (allowed_of hd) K hK hcv hfull hMc hMconn hM hcover
  exact ⟨hN, hPE, hAff⟩

end ProjectiveFaces.Rigidity
