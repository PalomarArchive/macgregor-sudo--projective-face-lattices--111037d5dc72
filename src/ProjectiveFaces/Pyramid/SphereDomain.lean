module

public import ProjectiveFaces.Topology.OpenMaps
public import ProjectiveFaces.Topology.RelativeSphere
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Invariance of domain on spheres and on relative boundaries of convex bodies

Brouwer's invariance of domain for the unit sphere of a finite-dimensional real inner product
space: a map that is continuous and injective on an open subset of the sphere has open image.
The proof reads the map in two stereographic charts, one centred at the antipode of the point
and one at the antipode of its image, and applies invariance of domain between two hyperplanes
of the same dimension (`ProjectiveFaces.Topology.openInEqualDim`).

Since the relative boundary of a compact convex set is homeomorphic to a sphere
(`ProjectiveFaces.Topology.relativeSphere`), the same holds there. The form used in the pyramid
proposition, `eventually_mem_image`, is stated for a map of the ambient space: if `F` is
continuous and injective on a relatively open subset `W` of the relative boundary and maps it
into the relative boundary, then every relative boundary point near `F x`, `x ∈ W`, lies in
`F '' W`.

Reference: L. E. J. Brouwer, *Beweis der Invarianz des n-dimensionalen Gebietes*, Math. Ann. 71
(1912), 305–313.
-/

@[expose] public section

open Set Module Metric Filter
open _root_.Topology

namespace ProjectiveFaces.Pyramid

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The hyperplanes orthogonal to two nonzero vectors have the same dimension. -/
theorem finrank_orthogonal_eq {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) :
    finrank ℝ (ℝ ∙ a)ᗮ = finrank ℝ (ℝ ∙ b)ᗮ := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ a)
  have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ b)
  rw [finrank_span_singleton ha] at h1
  rw [finrank_span_singleton hb] at h2
  omega

omit [FiniteDimensional ℝ E] in
/-- A point of the sphere different from the pole lies in the source of the stereographic chart
centred at the pole. -/
theorem mem_stereographic_source {p x : sphere (0 : E) 1} (h : x ≠ p) :
    x ∈ (stereographic (norm_eq_of_mem_sphere p)).source := by
  rw [stereographic_source, mem_compl_iff, mem_singleton_iff]
  intro e
  exact h (by rw [e])

omit [FiniteDimensional ℝ E] in
/-- No point of the unit sphere is its own antipode. -/
theorem ne_neg_sphere (x : sphere (0 : E) 1) : x ≠ -x := by
  intro e
  have h1 : (x : E) = -(x : E) := congrArg Subtype.val e
  have h0 : (x : E) = 0 := by
    have : (2 : ℝ) • (x : E) = 0 := by rw [two_smul]; nth_rewrite 2 [h1]; simp
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have := norm_eq_of_mem_sphere x
  rw [h0, norm_zero] at this
  exact zero_ne_one this

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem coe_sphere_ne_zero (x : sphere (0 : E) 1) : (x : E) ≠ 0 := by
  intro h
  have := norm_eq_of_mem_sphere x
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- Invariance of domain on the unit sphere: a map continuous and injective on an open set of the
sphere has open image. -/
theorem sphere_isOpen_image {W : Set (sphere (0 : E) 1)} (hW : IsOpen W)
    {g : sphere (0 : E) 1 → sphere (0 : E) 1} (hg : ContinuousOn g W) (hinj : InjOn g W) :
    IsOpen (g '' W) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨w, hwW, rfl⟩
  set φ := stereographic (norm_eq_of_mem_sphere (-w)) with hφ
  set ψ := stereographic (norm_eq_of_mem_sphere (-(g w))) with hψ
  set W' : Set (sphere (0 : E) 1) := (W ∩ g ⁻¹' ψ.source) ∩ φ.source with hW'def
  have hW'o : IsOpen W' := (hg.isOpen_inter_preimage hW ψ.open_source).inter φ.open_source
  have hW'W : W' ⊆ W := fun x hx => hx.1.1
  set D := φ '' W' with hDdef
  have hD : IsOpen D := φ.isOpen_image_of_subset_source hW'o (fun x hx => hx.2)
  set F : (ℝ ∙ ((-w : sphere (0 : E) 1) : E))ᗮ → (ℝ ∙ ((-(g w) : sphere (0 : E) 1) : E))ᗮ :=
    fun u => ψ (g (φ.symm u)) with hFdef
  have hsymm : ∀ u ∈ D, φ.symm u ∈ W' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [φ.left_inv hx.2]
    exact hx
  have htgt : ∀ u, u ∈ φ.target := fun u => by rw [hφ, stereographic_target]; trivial
  have hFc : ContinuousOn F D := by
    have h1 : ContinuousOn φ.symm D := φ.continuousOn_symm.mono (fun u _ => htgt u)
    have h2 : ContinuousOn g W' := hg.mono hW'W
    exact ψ.continuousOn.comp (h2.comp h1 (fun u hu => hsymm u hu)) (fun u hu => (hsymm u hu).1.2)
  have hFi : InjOn F D := by
    intro u hu v hv huv
    have e1 := ψ.injOn (hsymm u hu).1.2 (hsymm v hv).1.2 huv
    have e2 := hinj (hW'W (hsymm u hu)) (hW'W (hsymm v hv)) e1
    rw [← φ.right_inv (htgt u), ← φ.right_inv (htgt v), e2]
  have hdim := finrank_orthogonal_eq (coe_sphere_ne_zero (-w)) (coe_sphere_ne_zero (-(g w)))
  obtain ⟨hFD, -⟩ := ProjectiveFaces.Topology.openInEqualDim hdim hD hFc hFi
  have hwW' : w ∈ W' :=
    ⟨⟨hwW, mem_stereographic_source (ne_neg_sphere (g w))⟩,
      mem_stereographic_source (ne_neg_sphere w)⟩
  refine ⟨ψ.symm '' (F '' D), ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨φ.symm u, hW'W (hsymm u hu), ?_⟩
    simp only [hFdef]
    rw [ψ.left_inv (hsymm u hu).1.2]
  · refine ψ.symm.isOpen_image_of_subset_source hFD ?_
    intro u _
    rw [OpenPartialHomeomorph.symm_source, hψ, stereographic_target]
    trivial
  · refine ⟨F (φ w), ⟨φ w, ⟨w, hwW', rfl⟩, rfl⟩, ?_⟩
    simp only [hFdef]
    rw [φ.left_inv hwW'.2, ψ.left_inv hwW'.1.2]

end Sphere

section Frontier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Invariance of domain on the relative boundary of a compact convex set. -/
theorem frontier_isOpen_image {K : Set E} (hKc : IsCompact K) (hKv : Convex ℝ K)
    {W : Set (intrinsicFrontier ℝ K)} (hW : IsOpen W)
    {g : intrinsicFrontier ℝ K → intrinsicFrontier ℝ K} (hg : ContinuousOn g W)
    (hinj : InjOn g W) : IsOpen (g '' W) := by
  obtain ⟨e⟩ := ProjectiveFaces.Topology.relativeSphere hKc hKv
  set g' := e ∘ g ∘ e.symm with hg'
  have hW' : IsOpen (e '' W) := e.isOpen_image.mpr hW
  have h1 : ContinuousOn g' (e '' W) := by
    refine e.continuous.comp_continuousOn (hg.comp e.symm.continuous.continuousOn ?_)
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  have h2 : InjOn g' (e '' W) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    simp only [hg', Function.comp_apply, Homeomorph.symm_apply_apply] at h
    rw [hinj hx hy (e.injective h)]
  have h3 := sphere_isOpen_image hW' h1 h2
  have heq : g '' W = e.symm '' (g' '' (e '' W)) := by
    rw [Set.image_image, Set.image_image]
    simp [hg']
  rw [heq]
  exact e.symm.isOpen_image.mpr h3

/-- Invariance of domain on the relative boundary `B` of a compact convex set, for a map of the
ambient space. Let `W = O ∩ B` with `O` open, and let `F` be continuous and injective on `W` with
`F(W) ⊆ B`. Then for `x ∈ W` every point of `B` close enough to `F x` lies in `F '' W`. -/
theorem eventually_mem_image {K : Set E} (hKc : IsCompact K) (hKv : Convex ℝ K)
    {O W : Set E} (hO : IsOpen O) (hWO : W = O ∩ intrinsicFrontier ℝ K) {F : E → E}
    (hF : ContinuousOn F W) (hFi : InjOn F W) (hFB : MapsTo F W (intrinsicFrontier ℝ K))
    {x : E} (hx : x ∈ W) :
    ∀ᶠ u in 𝓝 (F x), u ∈ intrinsicFrontier ℝ K → u ∈ F '' W := by
  classical
  set B := intrinsicFrontier ℝ K with hB
  let G : B → B := fun z => if h : F z ∈ B then ⟨F z, h⟩ else z
  have hG : ∀ z : B, (z : E) ∈ W → ((G z : B) : E) = F z := by
    intro z hz
    simp [G, hFB hz]
  set W₀ : Set B := Subtype.val ⁻¹' W with hW₀
  have hW₀o : IsOpen W₀ := by
    have : W₀ = Subtype.val ⁻¹' O := by
      ext z
      simp [hW₀, hWO]
    rw [this]
    exact hO.preimage continuous_subtype_val
  have hGc : ContinuousOn G W₀ := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr (f := F ∘ Subtype.val)
      (hF.comp continuous_subtype_val.continuousOn (fun z hz => hz)) ?_
    intro z hz
    exact hG z hz
  have hGi : InjOn G W₀ := by
    intro a ha b hb hab
    have := congrArg Subtype.val hab
    rw [hG a ha, hG b hb] at this
    exact Subtype.ext (hFi ha hb this)
  have hopen := frontier_isOpen_image hKc hKv hW₀o hGc hGi
  obtain ⟨T, hT, hTeq⟩ := isOpen_induced_iff.mp hopen
  have hxB : x ∈ B := (hWO ▸ hx).2
  have hFxT : F x ∈ T := by
    have hmem : G ⟨x, hxB⟩ ∈ G '' W₀ := ⟨⟨x, hxB⟩, hx, rfl⟩
    rw [← hTeq] at hmem
    have := hG ⟨x, hxB⟩ hx
    simp only at this
    rw [← this]
    exact hmem
  filter_upwards [hT.mem_nhds hFxT] with u hu huB
  have hmem : (⟨u, huB⟩ : B) ∈ G '' W₀ := by
    rw [← hTeq]
    exact hu
  obtain ⟨z, hz, hzu⟩ := hmem
  refine ⟨z, hz, ?_⟩
  have := congrArg Subtype.val hzu
  rw [hG z hz] at this
  exact this

end Frontier

end ProjectiveFaces.Pyramid
