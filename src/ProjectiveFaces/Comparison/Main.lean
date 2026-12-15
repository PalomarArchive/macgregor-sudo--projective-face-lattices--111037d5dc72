module

public import ProjectiveFaces.Higher.Main

/-!
# Corollary 5.3: comparison of bodies with projective face lattices

An affine isomorphism `K ≅ L` (affine maps of the ambient spaces, mutually inverse on the two sets)
carries faces to faces and so identifies the face lattices (`faceIsoOfAffIso`). By Theorems 4.7
and 5.2 (`ProjectiveFaces.Higher.higherState`), a compact convex body whose faces form a projective
space of dimension `r ≥ 2` is affinely isomorphic to `St_{r+1}(D)`; in the plane case `r = 2`
the dimension `3d + 2` determines `D`, so two such bodies of equal dimension are affinely
isomorphic and have isomorphic planes (`projectiveConsequences`).

Reference: D. Labardini-Fragoso, M. Neumann-Coto and M. Takane, *Cones and convex bodies
with modular face lattices*, Proc. Amer. Math. Soc. 140 (2012), 4337–4350, §6.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Comparison

open Set
open ProjectiveFacesTargets

section Aff

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-- Affine isomorphism of sets is symmetric. (The same statement is proved in
`ProjectiveFaces.Modular.AffIsoOn.symm'` of this package.) -/
theorem affIsoOn_symm {A : Set E} {B : Set F} (h : AffIsoOn A B) : AffIsoOn B A := by
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := h
  exact ⟨g, f, hg, hf, hfg, hgf⟩

/-- Affine isomorphism of sets is transitive. (The same statement is proved in
`ProjectiveFaces.Modular.AffIsoOn.trans'` of this package.) -/
theorem affIsoOn_trans {A : Set E} {B : Set F} {C : Set G} (h₁ : AffIsoOn A B)
    (h₂ : AffIsoOn B C) : AffIsoOn A C := by
  obtain ⟨f₁, g₁, hf₁, hg₁, hgf₁, hfg₁⟩ := h₁
  obtain ⟨f₂, g₂, hf₂, hg₂, hgf₂, hfg₂⟩ := h₂
  refine ⟨f₂.comp f₁, g₁.comp g₂, hf₂.comp hf₁, hg₁.comp hg₂, fun x hx => ?_, fun z hz => ?_⟩
  · simp only [AffineMap.coe_comp, Function.comp_apply]
    rw [hgf₂ _ (hf₁ hx), hgf₁ _ hx]
  · simp only [AffineMap.coe_comp, Function.comp_apply]
    rw [hfg₁ _ (hg₂ hz), hfg₂ _ hz]

end Aff

variable {N M : ℕ}

/-- The image of a face under an affine map with a left inverse on `K` mapping `L` back into `K`
is a face of `L`. -/
theorem isFace_image {K : Set (U N)} {L : Set (U M)} {f : U N →ᵃ[ℝ] U M} {g : U M →ᵃ[ℝ] U N}
    (hf : MapsTo f K L) (hg : MapsTo g L K) (hgf : ∀ x ∈ K, g (f x) = x)
    (hfg : ∀ y ∈ L, f (g y) = y) {F : Set (U N)} (hF : IsFace K F) : IsFace L (f '' F) := by
  refine ⟨hF.1.affine_image f, ⟨?_, fun y₁ hy₁ y₂ hy₂ z hz hseg => ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hf (hF.2.subset hx)
  · obtain ⟨x, hx, rfl⟩ := hz
    have hseg' : g (f x) ∈ openSegment ℝ (g y₁) (g y₂) := by
      rw [← image_openSegment]; exact mem_image_of_mem _ hseg
    rw [hgf _ (hF.2.subset hx)] at hseg'
    have h1 := hF.2.left_mem_of_mem_openSegment (hg hy₁) (hg hy₂) hx hseg'
    exact ⟨g y₁, h1, hfg _ hy₁⟩

/-- **Affine isomorphisms preserve faces**: an affine isomorphism `K ≅ L` identifies the face
lattices of `K` and `L`. -/
theorem faceIsoOfAffIso {K : Set (U N)} {L : Set (U M)} (h : AffIsoOn K L) :
    Nonempty (Face K ≃o Face L) := by
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := h
  have back : ∀ F : Face K, g '' (f '' F.1) = F.1 := fun F => by
    rw [image_image]
    exact (image_congr fun x hx => hgf x (F.2.2.subset hx)).trans (image_id _)
  have forth : ∀ G : Face L, f '' (g '' G.1) = G.1 := fun G => by
    rw [image_image]
    exact (image_congr fun y hy => hfg y (G.2.2.subset hy)).trans (image_id _)
  refine ⟨{ toFun := fun F => ⟨f '' F.1, isFace_image hf hg hgf hfg F.2⟩
            invFun := fun G => ⟨g '' G.1, isFace_image hg hf hfg hgf G.2⟩
            left_inv := fun F => Subtype.ext (back F)
            right_inv := fun G => Subtype.ext (forth G)
            map_rel_iff' := ?_ }⟩
  intro F F'
  constructor
  · intro hle
    have : g '' (f '' F.1) ⊆ g '' (f '' F'.1) := image_mono hle
    rwa [back, back] at this
  · intro hle; exact image_mono hle

/-- **Corollary 5.3.** (i) Two compact convex bodies of the same dimension whose faces form
projective planes have isomorphic planes and are affinely isomorphic. (ii) A compact convex body
whose faces form a projective space of dimension `r ≥ 2` is affinely isomorphic to `St_{r+1}(D)`
for `D = ℝ, ℂ, ℍ`, or `D = 𝕆` when `r = 2`. -/
theorem projectiveConsequences :
    (∀ {N M : ℕ} (K : Set (U N)) (K' : Set (U M)), IsCompact K → Convex ℝ K →
      IsCompact K' → Convex ℝ K' →
      ∀ {P P' : Type} (ℒ : Set (Set P)) (ℒ' : Set (Set P')), IsProjectiveSpace ℒ →
      IsProjectiveSpace ℒ' → HasProjDim ℒ 2 → HasProjDim ℒ' 2 →
      Nonempty (Flat ℒ ≃o Face K) → Nonempty (Flat ℒ' ≃o Face K') → adim K = adim K' →
        Nonempty (Flat ℒ ≃o Flat ℒ') ∧ AffIsoOn K K') ∧
    (∀ {N : ℕ} (K : Set (U N)), IsCompact K → Convex ℝ K →
      ∀ {P : Type} (ℒ : Set (Set P)), IsProjectiveSpace ℒ → ∀ r : ℕ, 2 ≤ r →
      HasProjDim ℒ r → Nonempty (Flat ℒ ≃o Face K) →
        ∃ d : ℕ, Allowed (r + 1) d ∧ AffIsoOn K (St (r + 1) d)) := by
  refine ⟨fun K K' hK hcv hK' hcv' P P' ℒ ℒ' hP hP' hd hd' ⟨h⟩ ⟨h'⟩ hdim => ?_,
    fun K hK hcv P ℒ hP r hr hd ⟨h⟩ => ?_⟩
  · obtain ⟨d, -, hKS, hKd, -⟩ :=
      ProjectiveFaces.Higher.higherState K hK hcv ℒ hP 2 le_rfl hd h
    obtain ⟨d', -, hKS', hKd', -⟩ :=
      ProjectiveFaces.Higher.higherState K' hK' hcv' ℒ' hP' 2 le_rfl hd' h'
    have hdd : d = d' := by rw [hdim] at hKd; omega
    subst hdd
    have hiso : AffIsoOn K K' := affIsoOn_trans hKS (affIsoOn_symm hKS')
    obtain ⟨φ⟩ := faceIsoOfAffIso hiso
    exact ⟨⟨(h.trans φ).trans h'.symm⟩, hiso⟩
  · obtain ⟨d, hA, hKS, -⟩ := ProjectiveFaces.Higher.higherState K hK hcv ℒ hP r hr hd h
    exact ⟨d, hA, hKS⟩

end ProjectiveFaces.Comparison
