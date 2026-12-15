module

public import ProjectiveFaces.FreeJoin.Decompose

/-!
# The face lattice of a free join is the product of the face lattices

Let `K` be the convex hull of the union of finitely many convex sets `F i` in a real normed space
whose lifted spans `span (liftPt '' F i)` in `ℝ × V` are independent. Then every point of the
lifted cone `C(K)` is uniquely a sum of points of the cones `C(F i)`, and:

* `freeJoin_faces`: the faces of `K` are order-isomorphic to the product of the faces of the
  `F i`, by `G ↦ (G ∩ F i)ᵢ` with inverse `(Gᵢ) ↦ convexHull (⋃ Gᵢ)`;
* `freeJoin_modular_iff`: hence the face lattice of `K` is modular iff each factor's is.

This is the structural half of the reverse direction of Corollary 5.4 of the paper (the face
lattice of a free join is the product of the face lattices of the factors). References:
G. P. Barker, *Theory of cones*, Linear Algebra Appl. 39 (1981), Theorem 2.A.23;
D. Labardini-Fragoso, M. Neumann-Coto and M. Takane, Lemma 1.
-/

@[expose] public section

namespace ProjectiveFaces.FreeJoin

open Set Module ProjectiveFaces.Faces ProjectiveFaces.Homogeneous

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The cone over the convex hull of a union is the sum of the cones. -/
theorem liftCone_convexHull_iUnion {ι : Type*} (S : ι → Set V) :
    liftCone (convexHull ℝ (⋃ i, S i)) = ⨆ i, liftCone (S i) := by
  refine le_antisymm ?_ (iSup_le fun i => liftCone_mono (subset_iUnion S i |>.trans
    (subset_convexHull ℝ _)))
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  have hconv : Convex ℝ {x : V | liftPt x ∈ ⨆ i, liftCone (S i)} := by
    intro x hx y hy a b ha hb hab
    have : liftPt (a • x + b • y) = a • liftPt x + b • liftPt y := by
      ext
      · simp [hab]
      · simp
    show liftPt (a • x + b • y) ∈ (⨆ i, liftCone (S i))
    rw [this]
    exact Submodule.add_mem _ (PointedCone.smul_mem _ ha hx) (PointedCone.smul_mem _ hb hy)
  have hsub : (⋃ i, S i) ⊆ {x : V | liftPt x ∈ ⨆ i, liftCone (S i)} :=
    iUnion_subset fun i y hy => (le_iSup (fun i => liftCone (S i)) i) (liftPt_mem_liftCone hy)
  exact convexHull_min hsub hconv hx

/-- Membership in a finite sum of cones. -/
theorem mem_iSup_liftCone {ι : Type*} [Fintype ι] (S : ι → Set V) {p : ℝ × V} :
    p ∈ ⨆ i, liftCone (S i) ↔ ∃ c : ι → ℝ × V, (∀ i, c i ∈ liftCone (S i)) ∧ ∑ i, c i = p := by
  classical
  have : (⨆ i, liftCone (S i)) = ⨆ i ∈ (Finset.univ : Finset ι), liftCone (S i) := by simp
  rw [this, Submodule.mem_iSup_finset_iff_exists_sum]
  constructor
  · rintro ⟨μ, hμ⟩
    exact ⟨fun i => μ i, fun i => (μ i).2, hμ⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun i => ⟨c i, hc i⟩, rfl⟩

theorem liftCone_inter_subset {G F : Set V} (hG : Convex ℝ G) (hF : Convex ℝ F) {p : ℝ × V}
    (hpG : p ∈ liftCone G) (hpF : p ∈ liftCone F) : p ∈ liftCone (G ∩ F) := by
  by_cases hp : p = 0
  · rw [hp]; exact (liftCone _).zero_mem
  obtain ⟨h1, hxG, he⟩ := ray_norm hG hpG hp
  obtain ⟨-, hxF, -⟩ := ray_norm hF hpF hp
  rw [he]
  exact smul_liftPt_mem h1.le ⟨hxG, hxF⟩

theorem liftCone_le_span (S : Set V) :
    ∀ p ∈ liftCone S, p ∈ Submodule.span ℝ (liftPt '' S) := by
  intro p hp
  rw [← span_liftCone]
  exact Submodule.subset_span hp

section Product

variable {K : Set V} {ι : Type*} [Fintype ι] {F : ι → Set V}

/-- Uniqueness of the decomposition of a vector over independent lifted spans. -/
theorem sum_eq_sum_of_iSupIndep
    (hind : iSupIndep fun i => Submodule.span ℝ (liftPt '' F i)) {v w : ι → ℝ × V}
    (hv : ∀ i, v i ∈ Submodule.span ℝ (liftPt '' F i))
    (hw : ∀ i, w i ∈ Submodule.span ℝ (liftPt '' F i)) (h : ∑ i, v i = ∑ i, w i) (i : ι) :
    v i = w i :=
  (iSupIndep_iff_finsetSum_eq_imp_eq _).1 hind Finset.univ v w
    (fun i _ => ⟨hv i, hw i⟩) h i (Finset.mem_univ i)


/-- Every face of `K` is the convex hull of its intersections with the `F i`. -/
theorem face_eq_convexHull_inter (hFc : ∀ i, Convex ℝ (F i))
    (hhull : K = convexHull ℝ (⋃ i, F i)) {G : Set V} (hGc : Convex ℝ G) (hG : IsExtreme ℝ K G) :
    convexHull ℝ (⋃ i, G ∩ F i) = G := by
  have hKc : Convex ℝ K := hhull ▸ convex_convexHull ℝ _
  refine Subset.antisymm (convexHull_min (iUnion_subset fun i => inter_subset_left) hGc)
    fun x hx => ?_
  have hxK : liftPt x ∈ liftCone K := liftPt_mem_liftCone (hG.1 hx)
  rw [hhull, liftCone_convexHull_iUnion, mem_iSup_liftCone] at hxK
  obtain ⟨c, hc, hsum⟩ := hxK
  have hface := liftCone_isFaceOf hKc hG hGc
  have hcK : ∀ i, c i ∈ liftCone K := fun i =>
    liftCone_mono (hhull ▸ (subset_iUnion F i).trans (subset_convexHull ℝ _)) (hc i)
  have hcG : ∀ i, c i ∈ liftCone G := fun i =>
    hface.mem_of_sum_mem hcK (hsum ▸ liftPt_mem_liftCone hx) i
  have : liftPt x ∈ liftCone (convexHull ℝ (⋃ i, G ∩ F i)) := by
    rw [liftCone_convexHull_iUnion, mem_iSup_liftCone]
    exact ⟨c, fun i => liftCone_inter_subset hGc (hFc i) (hcG i) (hc i), hsum⟩
  exact mem_of_smul_liftPt_mem (convex_convexHull ℝ _) one_pos (by simpa using this)

/-- The convex hull of faces `G i ⊆ F i` meets each `F j` in `G j`. -/
theorem convexHull_inter_eq (hind : iSupIndep fun i => Submodule.span ℝ (liftPt '' F i))
    {G : ι → Set V} (hG : ∀ i, G i ⊆ F i) (hGc : ∀ i, Convex ℝ (G i))
    (j : ι) : convexHull ℝ (⋃ i, G i) ∩ F j = G j := by
  classical
  refine Subset.antisymm (fun x ⟨hx, hxF⟩ => ?_)
    (subset_inter ((subset_iUnion G j).trans (subset_convexHull ℝ _)) (hG j))
  have hxH : liftPt x ∈ liftCone (convexHull ℝ (⋃ i, G i)) := liftPt_mem_liftCone hx
  rw [liftCone_convexHull_iUnion, mem_iSup_liftCone] at hxH
  obtain ⟨c, hc, hsum⟩ := hxH
  have hsum' : ∑ i, c i = ∑ i, (if i = j then liftPt x else 0) := by
    rw [hsum, Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j)]
  have := sum_eq_sum_of_iSupIndep hind
    (fun i => liftCone_le_span _ _ (liftCone_mono (hG i) (hc i)))
    (fun i => by
      split_ifs with h
      · subst h; exact Submodule.subset_span ⟨x, hxF, rfl⟩
      · exact Submodule.zero_mem _) hsum' j
  rw [ite_eq_left rfl] at this
  exact mem_of_smul_liftPt_mem (hGc j) one_pos (by simpa [← this] using hc j)

/-- The convex hull of faces `G i` of the `F i` is a face of `K`. -/
theorem isExtreme_convexHull (hFc : ∀ i, Convex ℝ (F i)) (hhull : K = convexHull ℝ (⋃ i, F i))
    (hind : iSupIndep fun i => Submodule.span ℝ (liftPt '' F i)) {G : ι → Set V}
    (hGc : ∀ i, Convex ℝ (G i))
    (hG : ∀ i, IsExtreme ℝ (F i) (G i)) : IsExtreme ℝ K (convexHull ℝ (⋃ i, G i)) := by
  have hsubK : ∀ i, F i ⊆ K := fun i => hhull ▸ (subset_iUnion F i).trans (subset_convexHull ℝ _)
  -- decomposition of a lifted point of `K`
  have hdec : ∀ a ∈ K, ∃ c : ι → ℝ × V, (∀ i, c i ∈ liftCone (F i)) ∧ ∑ i, c i = liftPt a := by
    intro a ha
    have := liftPt_mem_liftCone ha
    rw [hhull, liftCone_convexHull_iUnion, mem_iSup_liftCone] at this
    exact this
  -- the points of `K` whose components lie in the cones over the `G i`
  have hback : ∀ c : ι → ℝ × V, (∀ i, c i ∈ liftCone (G i)) → ∀ a : V, ∑ i, c i = liftPt a →
      a ∈ convexHull ℝ (⋃ i, G i) := by
    intro c hc a ha
    have : liftPt a ∈ liftCone (convexHull ℝ (⋃ i, G i)) := by
      rw [liftCone_convexHull_iUnion, mem_iSup_liftCone]
      exact ⟨c, hc, ha⟩
    exact mem_of_smul_liftPt_mem (convex_convexHull ℝ _) one_pos (by simpa using this)
  refine ⟨convexHull_min (iUnion_subset fun i => (hG i).1.trans (hsubK i))
    (hhull ▸ convex_convexHull ℝ _), fun a ha b hb z hz hseg => ?_⟩
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hseg
  obtain ⟨ca, hca, hsa⟩ := hdec a ha
  obtain ⟨cb, hcb, hsb⟩ := hdec b hb
  have hzl := liftPt_mem_liftCone hz
  rw [liftCone_convexHull_iUnion, mem_iSup_liftCone] at hzl
  obtain ⟨cz, hcz, hsz⟩ := hzl
  have hlz : liftPt (α • a + β • b) = α • liftPt a + β • liftPt b := by
    ext
    · simp [hαβ]
    · simp
  have heq : ∀ i, cz i = α • ca i + β • cb i := by
    refine sum_eq_sum_of_iSupIndep hind
      (fun i => liftCone_le_span _ _ (liftCone_mono (hG i).1 (hcz i)))
      (fun i => Submodule.add_mem _ (Submodule.smul_mem _ _ (liftCone_le_span _ _ (hca i)))
        (Submodule.smul_mem _ _ (liftCone_le_span _ _ (hcb i)))) ?_
    rw [hsz, hlz, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hsa, hsb]
  have hface : ∀ i, (liftCone (G i)).IsFaceOf (liftCone (F i)) := fun i =>
    liftCone_isFaceOf (hFc i) (hG i) (hGc i)
  exact hback ca (fun i =>
    (hface i).mem_of_smul_add_smul_mem_left (hca i) (hcb i) hα hβ (heq i ▸ hcz i)) a hsa

/-- **The face lattice of a free join is the product of the face lattices.** If `K` is the
convex hull of the union of finitely many convex sets `F i` whose lifted spans are independent,
then `G ↦ (G ∩ F i)ᵢ` is an order isomorphism from the faces of `K` onto the product of the faces
of the `F i`; its inverse sends `(Gᵢ)` to `convexHull (⋃ Gᵢ)` (empty `Gᵢ` contribute nothing). -/
noncomputable def freeJoin_faces (hFc : ∀ i, Convex ℝ (F i))
    (hhull : K = convexHull ℝ (⋃ i, F i))
    (hind : iSupIndep fun i => Submodule.span ℝ (liftPt '' F i)) : Face K ≃o ∀ i, Face (F i) where
  toFun G i := ⟨(G : Set V) ∩ F i, G.2.1.inter (hFc i),
    inter_subset_right, fun a ha b hb z hz hseg =>
      ⟨G.2.2.2 ((hhull ▸ (subset_iUnion F i).trans (subset_convexHull ℝ _)) ha)
        ((hhull ▸ (subset_iUnion F i).trans (subset_convexHull ℝ _)) hb) hz.1 hseg, ha⟩⟩
  invFun g := ⟨convexHull ℝ (⋃ i, ((g i : Face (F i)) : Set V)), convex_convexHull ℝ _,
    isExtreme_convexHull hFc hhull hind (fun i => (g i).2.1) (fun i => (g i).2.2)⟩
  left_inv G := Subtype.ext (face_eq_convexHull_inter hFc hhull G.2.1 G.2.2)
  right_inv g := funext fun i => Subtype.ext
    (convexHull_inter_eq hind (fun i => (g i).2.2.1) (fun i => (g i).2.1) i)
  map_rel_iff' {G G'} := by
    constructor
    · intro h
      show (G : Set V) ⊆ G'
      rw [← face_eq_convexHull_inter hFc hhull G.2.1 G.2.2,
        ← face_eq_convexHull_inter hFc hhull G'.2.1 G'.2.2]
      exact convexHull_mono (iUnion_mono fun i => h i)
    · intro h i
      exact inter_subset_inter_left _ h

@[simp] theorem freeJoin_faces_apply_coe (hFc : ∀ i, Convex ℝ (F i))
    (hhull : K = convexHull ℝ (⋃ i, F i))
    (hind : iSupIndep fun i => Submodule.span ℝ (liftPt '' F i)) (G : Face K) (i : ι) :
    ((freeJoin_faces hFc hhull hind G i : Face (F i)) : Set V) = (G : Set V) ∩ F i := rfl

@[simp] theorem freeJoin_faces_symm_apply_coe (hFc : ∀ i, Convex ℝ (F i))
    (hhull : K = convexHull ℝ (⋃ i, F i))
    (hind : iSupIndep fun i => Submodule.span ℝ (liftPt '' F i)) (g : ∀ i, Face (F i)) :
    (((freeJoin_faces hFc hhull hind).symm g : Face K) : Set V) =
      convexHull ℝ (⋃ i, ((g i : Face (F i)) : Set V)) := rfl

omit [Fintype ι] in
/-- A product of modular lattices is modular. -/
theorem isModularLattice_pi {β : ι → Type*} [∀ i, Lattice (β i)]
    [∀ i, IsModularLattice (β i)] : IsModularLattice (∀ i, β i) :=
  ⟨fun {_} y {_} h i => IsModularLattice.sup_inf_le_assoc_of_le (y i) (h i)⟩

omit [Fintype ι] in
/-- A factor of a modular product of lattices with bottom is modular. -/
theorem isModularLattice_of_pi {β : ι → Type*} [DecidableEq ι] [∀ i, Lattice (β i)]
    [∀ i, OrderBot (β i)] [IsModularLattice (∀ i, β i)] (i : ι) : IsModularLattice (β i) := by
  refine ⟨fun {x} y {z} h => ?_⟩
  have hXZ : Function.update (⊥ : ∀ j, β j) i x ≤ Function.update (⊥ : ∀ j, β j) i z := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa using h
    · simp [Function.update_of_ne hj]
  have := IsModularLattice.sup_inf_le_assoc_of_le (Function.update (⊥ : ∀ j, β j) i y) hXZ i
  simpa using this

/-- **The face lattice of a free join is modular iff each factor's is.** -/
theorem freeJoin_modular_iff [DecidableEq ι] (hFc : ∀ i, Convex ℝ (F i))
    (hhull : K = convexHull ℝ (⋃ i, F i))
    (hind : iSupIndep fun i => Submodule.span ℝ (liftPt '' F i)) [Fact (Convex ℝ K)]
    [∀ i, Fact (Convex ℝ (F i))] :
    IsModularLattice (Face K) ↔ ∀ i, IsModularLattice (Face (F i)) := by
  constructor
  · intro _ i
    have : IsModularLattice (∀ i, Face (F i)) :=
      isModularLattice_of_orderIso (freeJoin_faces hFc hhull hind).symm
    exact isModularLattice_of_pi (β := fun i => Face (F i)) i
  · intro _
    have : IsModularLattice (∀ i, Face (F i)) :=
      isModularLattice_pi (β := fun i => Face (F i))
    exact isModularLattice_of_orderIso (freeJoin_faces hFc hhull hind)

end Product

end ProjectiveFaces.FreeJoin
