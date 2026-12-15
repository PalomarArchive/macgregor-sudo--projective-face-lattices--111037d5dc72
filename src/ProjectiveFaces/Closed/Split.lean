module

public import ProjectiveFaces.Canonical
public import ProjectiveFaces.Closed.Recession

/-!
# Splitting off the lineality space

Let `K ⊆ ℝ^N` be nonempty, closed and convex, `D` the span of its lineality space
`{v | ∀ x ∈ K, ∀ t, x + t v ∈ K}` and `W` a linear complement of `D`. This file proves:

* `mem_lineality_of_mem_span`: the span `D` of the lineality space is the lineality space itself;
* `face_add_mem`: every face of `K` is invariant under translation by `D` (each point of a face is
  the midpoint of its translates by `±v`);
* `linealitySplit`: the section `K₀ = K ∩ W` is closed, convex, nonempty and contains no line;
  `K` is affinely isomorphic to `K₀ × ℝ^ℓ` with `ℓ = dim D`; and `F ↦ F ∩ W` is an order
  isomorphism from the faces of `K` onto the faces of `K₀`;
* `AffIsoOn.trans`, `AffIsoOn.prod_univ`: affine isomorphisms compose and multiply by `ℝ^ℓ`.

This is the standard reduction of a closed convex set to a line-free one; see R. T. Rockafellar,
*Convex Analysis*, Princeton 1970, Theorem 8.3 and the discussion of lineality following
Corollary 8.4.1.
-/

@[expose] public section

namespace ProjectiveFaces.Closed

open Set Module ProjectiveFacesTargets

/-! ### Affine isomorphisms -/

section AffIso

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-- Affine isomorphism of sets is transitive. -/
theorem AffIsoOn.trans {H : Type*} [AddCommGroup H] [Module ℝ H] {A : Set E} {B : Set F}
    {C : Set H} (h₁ : AffIsoOn A B) (h₂ : AffIsoOn B C) : AffIsoOn A C := by
  obtain ⟨f₁, g₁, hf₁, hg₁, hgf₁, hfg₁⟩ := h₁
  obtain ⟨f₂, g₂, hf₂, hg₂, hgf₂, hfg₂⟩ := h₂
  refine ⟨f₂.comp f₁, g₁.comp g₂, hf₂.comp hf₁, hg₁.comp hg₂, fun x hx => ?_, fun y hy => ?_⟩
  · simp [hgf₂ _ (hf₁ hx), hgf₁ x hx]
  · simp [hfg₁ _ (hg₂ hy), hfg₂ y hy]

/-- An affine isomorphism `A ≅ B` gives `A × G ≅ B × G`. -/
theorem AffIsoOn.prod_univ {A : Set E} {B : Set F} (h : AffIsoOn A B) :
    AffIsoOn (A ×ˢ (univ : Set G)) (B ×ˢ (univ : Set G)) := by
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := h
  refine ⟨f.prodMap (AffineMap.id ℝ G), g.prodMap (AffineMap.id ℝ G), ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, z⟩ ⟨hx, -⟩; exact ⟨hf hx, trivial⟩
  · rintro ⟨y, z⟩ ⟨hy, -⟩; exact ⟨hg hy, trivial⟩
  · rintro ⟨x, z⟩ ⟨hx, -⟩; simp [hgf x hx]
  · rintro ⟨y, z⟩ ⟨hy, -⟩; simp [hfg y hy]

end AffIso

variable {N : ℕ}

/-! ### The lineality space -/

/-- The span of the lineality space consists of lineality directions. -/
theorem mem_lineality_of_mem_span {K : Set (U N)} {v : U N}
    (hv : v ∈ Submodule.span ℝ (lineality K)) : v ∈ lineality K := by
  induction hv using Submodule.span_induction with
  | mem v hv => exact hv
  | zero => intro x hx t; simpa using hx
  | add v w _ _ hv hw =>
    intro x hx t
    have := hw _ (hv x hx t) t
    rwa [smul_add, ← add_assoc]
  | smul c v _ hv =>
    intro x hx t
    have := hv x hx (t * c)
    rwa [smul_smul]

/-- The span of the lineality space is the lineality space. -/
theorem span_lineality_eq (K : Set (U N)) :
    (Submodule.span ℝ (lineality K) : Set (U N)) = lineality K :=
  Subset.antisymm (fun _ hv => mem_lineality_of_mem_span hv) Submodule.subset_span

/-- Every face of `K` is invariant under translations by the lineality space: a point `x` of the
face is the midpoint of `x - v` and `x + v`, both in `K`. -/
theorem face_add_mem {K F : Set (U N)} (hF : IsExtreme ℝ K F) {x v : U N} (hx : x ∈ F)
    (hv : v ∈ lineality K) : x + v ∈ F := by
  have hxK := hF.1 hx
  have hp : x + v ∈ K := by simpa using hv x hxK 1
  have hm : x + (-1 : ℝ) • v ∈ K := hv x hxK (-1)
  have hseg : x ∈ openSegment ℝ (x + (-1 : ℝ) • v) (x + v) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      rw [smul_add, smul_add, smul_smul, add_add_add_comm, ← add_smul]; norm_num⟩
  exact hF.right_mem_of_mem_openSegment hm hp hx hseg

/-! ### The section by a complement -/

section Section

variable {K : Set (U N)} {W : Submodule ℝ (U N)}
  (hW : IsCompl (Submodule.span ℝ (lineality K)) W)

/-- The projection onto the complement `W` along the span of the lineality space. -/
noncomputable abbrev secProj : U N →ₗ[ℝ] U N :=
  W.projection (Submodule.span ℝ (lineality K)) hW.symm

include hW

theorem secProj_mem (x : U N) : secProj hW x ∈ W := Submodule.projection_apply_mem _ _

theorem secProj_of_mem {x : U N} (hx : x ∈ W) : secProj hW x = x :=
  Submodule.projection_apply_of_mem_left _ hx

theorem sub_secProj_mem (x : U N) : x - secProj hW x ∈ lineality K := by
  apply mem_lineality_of_mem_span
  show x - W.projection _ hW.symm x ∈ _
  rw [← Submodule.projection_eq_self_sub_projection hW.symm x]
  exact Submodule.projection_apply_mem _ _

theorem secProj_mem_K {x : U N} (hx : x ∈ K) : secProj hW x ∈ K := by
  have := sub_secProj_mem hW x x hx (-1)
  rwa [neg_one_smul, neg_sub, add_sub_cancel] at this

theorem secProj_mem_section {x : U N} (hx : x ∈ K) : secProj hW x ∈ K ∩ (W : Set (U N)) :=
  ⟨secProj_mem_K hW hx, secProj_mem hW x⟩

/-- A face of `K` contains `x` iff it contains the projection of `x` to the section. -/
theorem mem_face_iff_secProj {F : Set (U N)} (hF : IsExtreme ℝ K F) {x : U N} :
    x ∈ F ↔ secProj hW x ∈ F := by
  constructor
  · intro h
    have := face_add_mem hF h (lineality_neg (sub_secProj_mem hW x))
    rwa [neg_sub, add_sub_cancel] at this
  · intro h
    have := face_add_mem hF h (sub_secProj_mem hW x)
    rwa [add_sub_cancel] at this
where
  lineality_neg {v : U N} (hv : v ∈ lineality K) : -v ∈ lineality K := by
    intro y hy t; simpa using hv y hy (-t)

omit hW in
/-- The section is a face-respecting retract: `F ↦ F ∩ W` sends faces of `K` to faces of the
section. -/
theorem isExtreme_inter_section {F : Set (U N)} (hF : IsExtreme ℝ K F) :
    IsExtreme ℝ (K ∩ (W : Set (U N))) (F ∩ W) := by
  exact ⟨fun x hx => ⟨hF.1 hx.1, hx.2⟩, fun x₁ h₁ x₂ h₂ x hx hseg =>
    ⟨hF.left_mem_of_mem_openSegment h₁.1 h₂.1 hx.1 hseg, h₁.2⟩⟩

/-- The preimage under the projection of a face of the section is a face of `K`. -/
theorem isExtreme_preimage {G : Set (U N)} (hG : IsExtreme ℝ (K ∩ (W : Set (U N))) G) :
    IsExtreme ℝ K (K ∩ secProj hW ⁻¹' G) := by
  refine ⟨inter_subset_left, fun x₁ h₁ x₂ h₂ x hx hseg => ?_⟩
  have hseg' : secProj hW x ∈ openSegment ℝ (secProj hW x₁) (secProj hW x₂) := by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
    exact ⟨a, b, ha, hb, hab, by simp only [map_add, map_smul]⟩
  exact ⟨h₁, hG.left_mem_of_mem_openSegment (secProj_mem_section hW h₁)
    (secProj_mem_section hW h₂) hx.2 hseg'⟩

/-- The order isomorphism `F ↦ F ∩ W` from the faces of `K` onto the faces of the section
`K ∩ W`. -/
noncomputable def faceSectionIso (hcv : Convex ℝ K) : Face K ≃o Face (K ∩ (W : Set (U N))) :=
  Equiv.toOrderIso
    { toFun := fun F => ⟨F.1 ∩ W, F.2.1.inter W.convex, isExtreme_inter_section F.2.2⟩
      invFun := fun G => ⟨K ∩ secProj hW ⁻¹' G.1,
        hcv.inter (G.2.1.linear_preimage _), isExtreme_preimage hW G.2.2⟩
      left_inv := by
        rintro ⟨F, hFc, hF⟩
        apply Subtype.ext
        ext x
        simp only [mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨hxK, hxF, -⟩
          exact (mem_face_iff_secProj hW hF).2 hxF
        · intro hxF
          exact ⟨hF.1 hxF, (mem_face_iff_secProj hW hF).1 hxF, secProj_mem hW x⟩
      right_inv := by
        rintro ⟨G, hGc, hG⟩
        apply Subtype.ext
        ext x
        simp only [mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨⟨-, hx⟩, hxW⟩
          rwa [secProj_of_mem hW hxW] at hx
        · intro hx
          have hx' := hG.1 hx
          exact ⟨⟨hx'.1, by rwa [secProj_of_mem hW hx'.2]⟩, hx'.2⟩ }
    (fun F₁ F₂ h => inter_subset_inter_left _ h)
    (fun G₁ G₂ h => inter_subset_inter_right _ (preimage_mono h))

@[simp] theorem faceSectionIso_apply (hcv : Convex ℝ K) (F : Face K) :
    (faceSectionIso hW hcv F).1 = F.1 ∩ W := rfl

/-- The section by a complement of the lineality space contains no line. -/
theorem lineFree_section (hK : IsClosed K) (hcv : Convex ℝ K) :
    LineFree (K ∩ (W : Set (U N))) := by
  intro x hx v hv
  have hvL : v ∈ lineality K := fun y hy t =>
    line_lineality hK hcv (fun t => (hv t).1) hy t
  have hvW : v ∈ W := by
    have h1 := (hv 1).2
    rw [one_smul] at h1
    simpa using W.sub_mem h1 hx.2
  have hvD : v ∈ Submodule.span ℝ (lineality K) := Submodule.subset_span hvL
  have := hW.inf_eq_bot
  rw [Submodule.eq_bot_iff] at this
  exact this v ⟨hvD, hvW⟩

/-- `K` is affinely isomorphic to `(K ∩ W) × ℝ^ℓ`, `ℓ` the dimension of the lineality space. -/
theorem affIsoOn_section_prod :
    AffIsoOn K ((K ∩ (W : Set (U N))) ×ˢ
      (univ : Set (U (finrank ℝ (Submodule.span ℝ (lineality K)))))) := by
  set D := Submodule.span ℝ (lineality K) with hDdef
  let eD : D ≃ₗ[ℝ] U (finrank ℝ D) := LinearEquiv.ofFinrankEq _ _ (by simp)
  let πD : U N →ₗ[ℝ] D := D.projectionOnto W hW
  let f : U N →ₗ[ℝ] U N × U (finrank ℝ D) := (secProj hW).prod (eD.toLinearMap ∘ₗ πD)
  let g : U N × U (finrank ℝ D) →ₗ[ℝ] U N := LinearMap.coprod LinearMap.id
    (D.subtype ∘ₗ eD.symm.toLinearMap)
  have hsum : ∀ x : U N, secProj hW x + (πD x : U N) = x := by
    intro x
    rw [add_comm]
    exact Submodule.projection_add_projection_eq_self hW x
  refine ⟨f.toAffineMap, g.toAffineMap, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨secProj_mem_section hW hx, trivial⟩
  · rintro ⟨y, z⟩ ⟨hy, -⟩
    have := mem_lineality_of_mem_span (eD.symm z).2 y hy.1 1
    simpa [g] using this
  · intro x hx
    simpa [f, g] using hsum x
  · rintro ⟨y, z⟩ ⟨hy, -⟩
    have hy0 : πD y = 0 := (Submodule.projectionOnto_apply_eq_zero_iff hW).2 hy.2
    have hd0 : secProj hW ((eD.symm z : D) : U N) = 0 :=
      (Submodule.projection_apply_eq_zero_iff hW.symm).2 (eD.symm z).2
    have hdd : πD ((eD.symm z : D) : U N) = eD.symm z :=
      Submodule.projectionOnto_apply_left hW _
    simp [f, g, map_add, hy0, hd0, hdd, secProj_of_mem hW hy.2]

end Section

/-- **Splitting off the lineality space.** Let `K ⊆ ℝ^N` be nonempty, closed and convex and let
`W` be a linear complement of the span `D` of its lineality space. Then `D` is the lineality
space; the section `K₀ = K ∩ W` is closed, convex, nonempty and contains no line; `K` is affinely
isomorphic to `K₀ × ℝ^ℓ` with `ℓ = dim D`; and `F ↦ F ∩ W` is an order isomorphism from the faces
of `K` onto the faces of `K₀`. -/
theorem linealitySplit {K : Set (U N)} (hne : K.Nonempty) (hK : IsClosed K) (hcv : Convex ℝ K)
    (W : Submodule ℝ (U N)) (hW : IsCompl (Submodule.span ℝ (lineality K)) W) :
    (Submodule.span ℝ (lineality K) : Set (U N)) = lineality K ∧
    IsClosed (K ∩ (W : Set (U N))) ∧ Convex ℝ (K ∩ (W : Set (U N))) ∧
    (K ∩ (W : Set (U N))).Nonempty ∧ LineFree (K ∩ (W : Set (U N))) ∧
    AffIsoOn K ((K ∩ (W : Set (U N))) ×ˢ
      (univ : Set (U (finrank ℝ (Submodule.span ℝ (lineality K)))))) ∧
    ∃ e : Face K ≃o Face (K ∩ (W : Set (U N))), ∀ F : Face K, (e F).1 = F.1 ∩ W := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨span_lineality_eq K, hK.inter (Submodule.isClosed_of_finiteDimensional W),
    hcv.inter W.convex, ⟨_, secProj_mem_section hW hx⟩, lineFree_section hW hK hcv,
    affIsoOn_section_prod hW, faceSectionIso hW hcv, fun _ => rfl⟩

end ProjectiveFaces.Closed
