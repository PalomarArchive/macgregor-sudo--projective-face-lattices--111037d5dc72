module

public import ProjectiveFaces.Incidence
public import ProjectiveFaces.Split
public import ProjectiveFaces.FreeJoin

/-!
# Face lattices of the factor kinds

* `nonempty_faceIso`: an affine isomorphism of sets (`AffIsoOn`) induces an order isomorphism of
  their face lattices (faces are carried to faces by the affine maps).
* `faceModular_iff`: for convex `K ⊆ ℝ^N` the modular law `FaceModular K` is modularity of the
  lattice of faces.
* `isModularLattice_of_cases`: a bounded lattice whose elements are `⊥`, `⊤` or atoms is modular.
* The face lattice of a point (`modular_singleton`), of a convex body whose relative boundary
  consists of extreme points (`modular_strict`) and of a set affinely isomorphic to a set whose
  faces form the flats of a projective space (`modular_of_projective`) is modular.
* Conversely, for a compact convex set whose face lattice has height at most two, the relative
  boundary consists of extreme points (`frontier_subset_extremePoints`), and a convex set with
  three distinct extreme points has affine dimension at least two (`two_le_finrank`).

Faces and affine maps: R. T. Rockafellar, *Convex Analysis* (1970), Section 18.
-/

@[expose] public section

namespace ProjectiveFaces.Modular

set_option linter.unusedSectionVars false

open Set Module Order ProjectiveFacesTargets ProjectiveFaces.Incidence

/-! ### Affine isomorphisms -/

section Affine

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The faces of a set `K` of a real vector space (convex extreme subsets, ordered by
inclusion). -/
abbrev FaceSet (K : Set E) : Type _ := {G : Set E // Convex ℝ G ∧ IsExtreme ℝ K G}

/-- An affine map with an inverse on `K` carries faces of `K` to faces of its image. -/
theorem face_image {K : Set E} {L : Set F} {f : E →ᵃ[ℝ] F} {g : F →ᵃ[ℝ] E}
    (hf : MapsTo f K L) (hg : MapsTo g L K) (hgf : ∀ x ∈ K, g (f x) = x)
    (hfg : ∀ y ∈ L, f (g y) = y) {G : Set E} (hG : Convex ℝ G ∧ IsExtreme ℝ K G) :
    Convex ℝ (f '' G) ∧ IsExtreme ℝ L (f '' G) := by
  refine ⟨hG.1.affine_image f, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hf (hG.2.1 hz)
  · intro u hu v hv w hw hseg
    obtain ⟨z, hz, rfl⟩ := hw
    have hmem : g (f z) ∈ openSegment ℝ (g u) (g v) := by
      rw [← image_openSegment]
      exact ⟨_, hseg, rfl⟩
    rw [hgf z (hG.2.1 hz)] at hmem
    exact ⟨g u, hG.2.2 (hg hu) (hg hv) hz hmem, hfg u hu⟩

/-- **Affine isomorphisms preserve face lattices.** If `K` and `L` are affinely isomorphic
(`AffIsoOn K L`), their face lattices are order-isomorphic (by `G ↦ f(G)`). -/
theorem nonempty_faceIso {K : Set E} {L : Set F} (h : AffIsoOn K L) :
    Nonempty (FaceSet K ≃o FaceSet L) := by
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := h
  have back : ∀ G : FaceSet K, g '' (f '' G.1) = G.1 := fun G => by
    rw [image_image]
    exact (image_congr fun x hx => hgf x (G.2.2.1 hx)).trans (image_id _)
  have forth : ∀ H : FaceSet L, f '' (g '' H.1) = H.1 := fun H => by
    rw [image_image]
    exact (image_congr fun x hx => hfg x (H.2.2.1 hx)).trans (image_id _)
  exact ⟨{ toFun := fun G => ⟨f '' G.1, face_image hf hg hgf hfg G.2⟩
           invFun := fun H => ⟨g '' H.1, face_image hg hf hfg hgf H.2⟩
           left_inv := fun G => Subtype.ext (back G)
           right_inv := fun H => Subtype.ext (forth H)
           map_rel_iff' := fun {G G'} => by
             show f '' G.1 ⊆ f '' G'.1 ↔ G.1 ⊆ G'.1
             refine ⟨fun hs => ?_, fun hs => image_mono hs⟩
             rw [← back G, ← back G']
             exact image_mono hs }⟩

end Affine

/-! ### The modular law for faces -/

/-- For faces `A, B` of a convex `K`, the join of `ProjectiveFacesTargets` is the join of the face
lattice `FreeJoin.faceJoin`. -/
theorem faceJoin_eq {N : ℕ} {K A B : Set (U N)} (hK : Convex ℝ K) (hA : A ⊆ K) (hB : B ⊆ K) :
    ProjectiveFacesTargets.faceJoin K A B = FreeJoin.faceJoin K A B := by
  have hset : {H | IsFace K H ∧ A ∪ B ⊆ H} =
      {H | Convex ℝ H ∧ IsExtreme ℝ K H ∧ A ∪ B ⊆ H} := by
    ext H; simp only [IsFace, mem_ofPred_eq, and_assoc]
  simp only [ProjectiveFacesTargets.faceJoin, FreeJoin.faceJoin, FreeJoin.faceHull, hset]
  have hmem : K ∈ {H | Convex ℝ H ∧ IsExtreme ℝ K H ∧ A ∪ B ⊆ H} :=
    ⟨hK, IsExtreme.refl ℝ K, union_subset hA hB⟩
  exact (inter_eq_right.2 (sInter_subset_of_mem hmem)).symm

/-- For convex `K ⊆ ℝ^N`, `FaceModular K` says exactly that the lattice of faces is modular. -/
theorem faceModular_iff {N : ℕ} {K : Set (U N)} [hK : Fact (Convex ℝ K)] :
    FaceModular K ↔ IsModularLattice (Faces.Face K) := by
  rw [FreeJoin.isModularLattice_iff]
  constructor
  · intro h F G H hFH
    have := h F.1 G.1 H.1 F.2 G.2 H.2 hFH
    rwa [faceJoin_eq hK.out F.2.2.1 (inter_subset_left.trans G.2.2.1),
      faceJoin_eq hK.out F.2.2.1 G.2.2.1] at this
  · intro h F G H hF hG hH hFH
    have := h ⟨F, hF⟩ ⟨G, hG⟩ ⟨H, hH⟩ hFH
    rwa [faceJoin_eq hK.out hF.2.1 (inter_subset_left.trans hG.2.1),
      faceJoin_eq hK.out hF.2.1 hG.2.1]

/-! ### Short lattices -/

/-- A bounded lattice in which every element is `⊥`, `⊤` or an atom is modular. -/
theorem isModularLattice_of_cases {α : Type*} [Lattice α] [BoundedOrder α]
    (h : ∀ x : α, x = ⊥ ∨ x = ⊤ ∨ IsAtom x) : IsModularLattice α := by
  refine ⟨fun {x} y {z} hxz => ?_⟩
  rcases h x with rfl | rfl | hx
  · simp
  · rw [top_le_iff.1 hxz]; simp
  · rcases h z with rfl | rfl | hz
    · exact absurd (le_bot_iff.1 hxz) hx.1
    · simp
    · have : x = z := (ProjectiveFaces.Split.atom_le_atom_iff hx hz).1 hxz
      subst this
      exact le_trans inf_le_right le_sup_left

/-! ### Faces in finite dimension -/

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The face lattice of a point is modular. -/
theorem modular_singleton {S : Set V} {x : V} (hS : S = {x}) [Fact (Convex ℝ S)] :
    IsModularLattice (Faces.Face S) := by
  refine isModularLattice_of_cases fun G => ?_
  have hsub : G.1 ⊆ {x} := hS ▸ G.2.2.1
  rcases subset_singleton_iff_eq.1 hsub with h | h
  · left; exact Subtype.ext (by rw [h, FreeJoin.coe_bot])
  · right; left; exact Subtype.ext (by rw [h, FreeJoin.coe_top, hS])

/-- A convex set all of whose points are extreme points of `S` has at most one point. -/
theorem eq_of_subset_extremePoints {S G : Set V} (hG : Convex ℝ G) (hGS : G ⊆ S)
    (hGe : G ⊆ S.extremePoints ℝ) {y z : V} (hy : y ∈ G) (hz : z ∈ G) : y = z := by
  have hm : midpoint ℝ y z ∈ G := hG.openSegment_subset hy hz (midpoint_mem_openSegment y z)
  obtain ⟨h1, h2⟩ := (mem_extremePoints.1 (hGe hm)).2 y (hGS hy) z (hGS hz)
    (midpoint_mem_openSegment y z)
  exact h1.trans h2.symm

/-- The face lattice of a convex set whose relative boundary consists of extreme points is
modular: its faces are `∅`, the set itself and its extreme points. -/
theorem modular_strict {S : Set V} [hS : Fact (Convex ℝ S)]
    (hfr : intrinsicFrontier ℝ S ⊆ S.extremePoints ℝ) : IsModularLattice (Faces.Face S) := by
  refine isModularLattice_of_cases fun G => ?_
  by_cases h0 : G.1 = ∅
  · left; exact Subtype.ext (by rw [h0, FreeJoin.coe_bot])
  by_cases h1 : G.1 = S
  · right; left; exact Subtype.ext (by rw [h1, FreeJoin.coe_top])
  right; right
  obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 h0
  have hGe : G.1 ⊆ S.extremePoints ℝ :=
    (Faces.face_subset_intrinsicFrontier G.2.2 h1).trans hfr
  have hGy : G.1 = {y} := by
    refine eq_singleton_iff_unique_mem.2 ⟨hy, fun z hz => ?_⟩
    exact eq_of_subset_extremePoints G.2.1 G.2.2.1 hGe hz hy
  refine ⟨fun h => h0 (by rw [h]; exact FreeJoin.coe_bot), fun H hH => ?_⟩
  have hsub : H.1 ⊆ {y} := hGy ▸ (le_of_lt hH : H ≤ G)
  rcases subset_singleton_iff_eq.1 hsub with h | h
  · exact Subtype.ext (by rw [h, FreeJoin.coe_bot])
  · exact absurd (Subtype.ext (h.trans hGy.symm)) (ne_of_lt hH)

/-- The face lattice of a set affinely isomorphic to a set `M` whose faces are the flats of a
projective space is modular. -/
theorem modular_of_projective {S : Set V} [Fact (Convex ℝ S)] {E : Type*} [AddCommGroup E]
    [Module ℝ E] {M : Set E}
    (hM : ∃ (P : Type) (ℒ : Set (Set P)), IsProjectiveSpace ℒ ∧ Nonempty (Flat ℒ ≃o FaceSet M))
    (h : AffIsoOn S M) : IsModularLattice (Faces.Face S) := by
  obtain ⟨P, ℒ, hP, ⟨ι⟩⟩ := hM
  obtain ⟨τ⟩ := nonempty_faceIso h
  have := Incidence.isModularLattice hP
  exact FreeJoin.isModularLattice_of_orderIso (ι.trans τ.symm).symm

variable [FiniteDimensional ℝ V]

/-- The face lattice of a set in finite dimension has finite height. -/
theorem height_top_ne_top {S : Set V} [Fact (Convex ℝ S)] :
    height (⊤ : Faces.Face S) ≠ ⊤ := by
  have : height (⊤ : Faces.Face S) ≤ (finrank ℝ (vectorSpan ℝ S) + 1 : ℕ) :=
    height_le_iff.2 fun p _ => by exact_mod_cast Faces.finiteFaceLength_ltSeries p
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) this

/-- If the face lattice of a compact convex set has height at most two, its relative boundary
consists of extreme points. -/
theorem frontier_subset_extremePoints {S : Set V} [hS : Fact (Convex ℝ S)] (hSc : IsCompact S)
    (h2 : height (⊤ : Faces.Face S) ≤ 2) : intrinsicFrontier ℝ S ⊆ S.extremePoints ℝ := by
  intro z hz
  have hzS : z ∈ S := intrinsicFrontier_subset hSc.isClosed hz
  obtain ⟨G, hGc, hG, hzG, hGS⟩ := Faces.exists_face_of_mem_intrinsicFrontier hS.out hzS hz
  let g : Faces.Face S := ⟨G, hGc, hG⟩
  have hgt : g < ⊤ := lt_top_iff_ne_top.2 fun h => hGS (congrArg Subtype.val h)
  have hgb : ⊥ < g := bot_lt_iff_ne_bot.2 fun h => by
    have : G = ∅ := (congrArg Subtype.val h).trans FreeJoin.coe_bot
    rw [this] at hzG; exact hzG
  have hfin : height g ≠ ⊤ := ne_top_of_le_ne_top height_top_ne_top (height_mono le_top)
  have hlt := height_strictMono hgt (lt_top_iff_ne_top.2 hfin)
  have hpos : height (⊥ : Faces.Face S) < height g :=
    height_strictMono hgb (lt_of_le_of_lt (height_mono bot_le) (lt_top_iff_ne_top.2 hfin))
  have h1 : height g = 1 := by
    have hb : height (⊥ : Faces.Face S) = 0 := height_eq_zero.2 isMin_bot
    rw [hb] at hpos
    generalize height g = k at hpos hlt hfin ⊢
    generalize height (⊤ : Faces.Face S) = t at hlt h2
    induction k using ENat.recTopCoe with
    | top => exact absurd rfl hfin
    | coe k =>
      induction t using ENat.recTopCoe with
      | top => simp at h2
      | coe t =>
        norm_cast at hpos hlt h2 ⊢
        omega
  obtain ⟨x, hx, hgx⟩ := (FreeJoin.isAtom_iff hSc).1 (isAtom_of_height_eq_one h1)
  have : z ∈ ({x} : Set V) := hgx ▸ hzG
  rw [mem_singleton_iff.1 this]; exact hx

/-- A set with three distinct extreme points has affine dimension at least two. -/
theorem two_le_finrank {S : Set V} {x y z : V} (hx : x ∈ S.extremePoints ℝ)
    (hy : y ∈ S.extremePoints ℝ) (hz : z ∈ S.extremePoints ℝ) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : 2 ≤ finrank ℝ (vectorSpan ℝ S) := by
  by_contra hlt
  push Not at hlt
  have hv : (⟨y - x, vsub_mem_vectorSpan ℝ hy.1 hx.1⟩ : vectorSpan ℝ S) ≠ 0 := by
    intro h; apply hxy; have := congrArg Subtype.val h; simp [sub_eq_zero] at this; exact this.symm
  have hpos : 0 < finrank ℝ (vectorSpan ℝ S) := Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, hv⟩
  have h1 : finrank ℝ (vectorSpan ℝ S) = 1 := by omega
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h1 hv
    ⟨z - x, vsub_mem_vectorSpan ℝ hz.1 hx.1⟩
  have hc' : z = x + c • (y - x) := by
    have : c • (y - x) = z - x := by simpa using congrArg Subtype.val hc
    rw [this]; abel
  have ext := fun {p : V} (hp : p ∈ S.extremePoints ℝ) => (mem_extremePoints.1 hp).2
  rcases lt_trichotomy c 0 with hc0 | rfl | hc0
  · -- `x` lies strictly between `z` and `y`
    have hc1 : (1 - c) ≠ 0 := by linarith
    have hmem : x ∈ openSegment ℝ z y := by
      refine ⟨1 / (1 - c), -c / (1 - c), by apply div_pos <;> linarith,
        by apply div_pos <;> linarith, by field_simp; ring, ?_⟩
      rw [hc']
      match_scalars <;> field_simp <;> ring
    exact hxz ((ext hx z hz.1 y hy.1 hmem).1).symm
  · simp at hc'; exact hxz hc'.symm
  rcases lt_trichotomy c 1 with hc1 | rfl | hc1
  · have hmem : z ∈ openSegment ℝ x y := by
      refine ⟨1 - c, c, by linarith, hc0, by ring, ?_⟩
      rw [hc']; module
    exact hxz (ext hz x hx.1 y hy.1 hmem).1
  · simp at hc'; exact hyz hc'.symm
  · have hmem : y ∈ openSegment ℝ x z := by
      refine ⟨1 - 1 / c, 1 / c, ?_, by positivity, by ring, ?_⟩
      · rw [sub_pos, div_lt_one (by linarith)]; exact hc1
      rw [hc']
      have : c ≠ 0 := by linarith
      match_scalars <;> field_simp; ring
    exact hxy (ext hy x hx.1 z hz.1 hmem).1

end Normed

end ProjectiveFaces.Modular
