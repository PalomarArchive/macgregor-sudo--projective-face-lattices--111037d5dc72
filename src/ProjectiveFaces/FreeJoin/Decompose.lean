module

public import ProjectiveFaces.FreeJoin.Direct

/-!
# A compact convex set with modular face lattice is the free join of its irreducible factors

Let `K` be a nonempty compact convex set in a finite-dimensional real normed space whose face
lattice is modular. The atoms of the face lattice are the extreme points; group them into classes
of collinearity (two extreme points are related if equal or the least face containing them has a
third extreme point), and let `factor i` be the least face containing the class `i`.

`modular_freeJoin`: there are finitely many classes, at least one, each factor is nonempty,
`K` is the convex hull of the union of the factors, the lifted spans of the factors are
independent and add up to the lifted span of `K`; each factor has a modular atomistic face
lattice in which any two atoms are related (it is irreducible); a factor whose extreme points
coincide is a point; and in any factor two distinct extreme points have a third extreme point in
the least face containing them.

This is Corollary 5.4 of the paper in the direction modular ⇒ free join, up to the identification
of the irreducible factors. References: G. Birkhoff, *Lattice Theory*, revised edition, Amer.
Math. Soc. Colloq. Publ. 25 (1948), decomposition of complemented modular lattices of finite
length; G. P. Barker, *Theory of cones*, Linear Algebra Appl. 39 (1981), Theorem 2.A.23;
D. Labardini-Fragoso, M. Neumann-Coto and M. Takane, Lemma 1 (convex joins of largest dimension).
-/

@[expose] public section

namespace ProjectiveFaces.FreeJoin

open Set Module ProjectiveFaces.Faces ProjectiveFaces.Homogeneous ProjectiveFaces.Hull

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The faces of a face `F` of `K` are the faces of `K` contained in `F`. -/
def faceIicIso {K : Set V} [Fact (Convex ℝ K)] (F : Face K) [Fact (Convex ℝ (F : Set V))] :
    Face (F : Set V) ≃o Set.Iic F where
  toFun G := ⟨⟨G.1, G.2.1, face_trans F.2.2 G.2.2⟩, G.2.2.1⟩
  invFun H := ⟨H.1.1, H.1.2.1, (subfaceInterval F.2.2 H.2).1 H.1.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- A lattice order-isomorphic to a modular lattice is modular. -/
theorem isModularLattice_of_orderIso {α β : Type*} [Lattice α] [Lattice β] [IsModularLattice β]
    (e : α ≃o β) : IsModularLattice α :=
  ⟨fun {x} y {z} h => by
    rw [← e.le_iff_le, e.map_inf, e.map_sup, e.map_sup, e.map_inf]
    exact IsModularLattice.sup_inf_le_assoc_of_le _ (e.le_iff_le.2 h)⟩

/-- Collinearity of atoms is transported back along an order isomorphism. -/
theorem atomRel_of_orderIso {α β : Type*} [Lattice α] [OrderBot α] [Lattice β] [OrderBot β]
    (e : α ≃o β) {a b : α} (h : Split.atomRel (e a) (e b)) : Split.atomRel a b := by
  rcases h with h | ⟨c, hc, hca, hcb, hle⟩
  · exact Or.inl (e.injective h)
  · refine Or.inr ⟨e.symm c, (e.symm.isAtom_iff c).2 hc, fun h => hca ?_, fun h => hcb ?_, ?_⟩
    · rw [← h, e.apply_symm_apply]
    · rw [← h, e.apply_symm_apply]
    · rw [← e.le_iff_le, e.apply_symm_apply, e.map_sup]
      exact hle

/-- The lifted span of the convex hull of a set is the lifted span of the set. -/
theorem convex_liftPt_preimage (M : Submodule ℝ (ℝ × V)) :
    Convex ℝ {x : V | liftPt x ∈ M} := by
  intro x hx y hy a b _ _ hab
  have : liftPt (a • x + b • y) = a • liftPt x + b • liftPt y := by
    ext
    · simp [hab]
    · simp
  show liftPt (a • x + b • y) ∈ M
  rw [this]
  exact M.add_mem (M.smul_mem a hx) (M.smul_mem b hy)

variable [FiniteDimensional ℝ V] {K : Set V} [hK : Fact (Convex ℝ K)]

section Factors

variable [IsModularLattice (Face K)]

/-- The factor of an atom class: the least face of `K` containing the extreme points of the
class. -/
abbrev factor (i : Split.atomClasses (Face K)) : Set V := (Split.factorFlat i : Face K)

omit [FiniteDimensional ℝ V] in
theorem factor_convex (i : Split.atomClasses (Face K)) : Convex ℝ (factor i) :=
  (Split.factorFlat i : Face K).2.1

omit [FiniteDimensional ℝ V] in
theorem factor_isExtreme (i : Split.atomClasses (Face K)) : IsExtreme ℝ K (factor i) :=
  (Split.factorFlat i : Face K).2.2

theorem factor_isCompact (hKc : IsCompact K) (i : Split.atomClasses (Face K)) :
    IsCompact (factor i) :=
  hKc.of_isClosed_subset (isClosed_face hKc.isClosed (factor_isExtreme i) (factor_convex i))
    (factor_isExtreme i).1

omit [FiniteDimensional ℝ V] in
theorem factor_nonempty (i : Split.atomClasses (Face K)) : (factor i).Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro h
  exact Split.factorFlat_ne_bot i (Subtype.ext h)

/-- An extreme point of `K` lying in a factor is an atom of that class. -/
theorem classOf_pointFace (hKc : IsCompact K) {x : V} (hx : x ∈ K.extremePoints ℝ)
    {i : Split.atomClasses (Face K)} (hxi : x ∈ factor i) :
    Split.classOf (pointFace hx) ((isAtom_iff hKc).2 ⟨x, hx, rfl⟩) = i := by
  have := isAtomistic (K := K) hKc
  exact (Split.atom_le_factorFlat_iff _).1 (singleton_subset_iff.2 hxi)

omit [FiniteDimensional ℝ V] in
/-- Each factor has a modular face lattice. -/
theorem factor_isModularLattice (i : Split.atomClasses (Face K))
    [Fact (Convex ℝ (factor i))] : IsModularLattice (Face (factor i)) :=
  isModularLattice_of_orderIso (faceIicIso (Split.factorFlat i))

/-- Each factor is irreducible: any two atoms of its face lattice are related. -/
theorem factor_atomRel (i : Split.atomClasses (Face K)) [Fact (Convex ℝ (factor i))]
    {a b : Face (factor i)} (ha : IsAtom a) (hb : IsAtom b) : Split.atomRel a b := by
  set e := faceIicIso (Split.factorFlat i)
  exact atomRel_of_orderIso e
    (Split.atomRel_of_isAtom_Iic ((e.isAtom_iff a).2 ha) ((e.isAtom_iff b).2 hb))

/-- A factor whose extreme points all coincide is a single point. -/
theorem factor_eq_singleton (hKc : IsCompact K) (i : Split.atomClasses (Face K))
    (h : ∀ x ∈ (factor i).extremePoints ℝ, ∀ y ∈ (factor i).extremePoints ℝ, x = y) :
    ∃ x, factor i = {x} := by
  obtain ⟨x, hx⟩ := (factor_isCompact hKc i).extremePoints_nonempty (factor_nonempty i)
  refine ⟨x, ?_⟩
  have hext : (factor i).extremePoints ℝ = {x} :=
    eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => h y hy x hx⟩
  rw [← exactExt (factor_isCompact hKc i) (factor_convex i), hext, convexHull_singleton]

/-- In a factor, two distinct extreme points have a third extreme point in the least face of the
factor containing them. -/
theorem factor_third_point (hKc : IsCompact K) (i : Split.atomClasses (Face K)) {x y : V}
    (hx : x ∈ (factor i).extremePoints ℝ) (hy : y ∈ (factor i).extremePoints ℝ) (hxy : x ≠ y) :
    ∃ z ∈ (factor i).extremePoints ℝ, z ≠ x ∧ z ≠ y ∧ z ∈ faceJoin (factor i) {x} {y} := by
  have := isAtomistic (K := K) hKc
  have hxK := (factor_isExtreme i).extremePoints_subset_extremePoints hx
  have hyK := (factor_isExtreme i).extremePoints_subset_extremePoints hy
  have hax : IsAtom (pointFace hxK) := (isAtom_iff hKc).2 ⟨x, hxK, rfl⟩
  have hay : IsAtom (pointFace hyK) := (isAtom_iff hKc).2 ⟨y, hyK, rfl⟩
  have hcls : Split.classOf _ hax = Split.classOf _ hay :=
    (classOf_pointFace hKc hxK hx.1).trans (classOf_pointFace hKc hyK hy.1).symm
  have hne : pointFace hxK ≠ pointFace hyK := fun h =>
    hxy (singleton_eq_singleton_iff.1 (congrArg Subtype.val h))
  obtain ⟨c, hc, hcx, hcy, hcle⟩ := Split.exists_third_atom hax hay hcls hne
  obtain ⟨z, hzK, hcz⟩ := (isAtom_iff hKc).1 hc
  have hzc : z ∈ (c : Set V) := hcz ▸ rfl
  have hsupi : pointFace hxK ⊔ pointFace hyK ≤ Split.factorFlat i :=
    sup_le (singleton_subset_iff.2 hx.1) (singleton_subset_iff.2 hy.1)
  have hzi : z ∈ factor i := (hcle.trans hsupi) hzc
  refine ⟨z, (factor_isExtreme i).extremePoints_eq ▸ ⟨hzi, hzK⟩, fun h => hcx ?_, fun h => hcy ?_,
    hzi, ?_⟩
  · exact Subtype.ext (hcz.trans (h ▸ rfl))
  · exact Subtype.ext (hcz.trans (h ▸ rfl))
  · rintro H ⟨hHc, hHe, hxyH⟩
    let H' : Face K := ⟨H, hHc, face_trans (factor_isExtreme i) hHe⟩
    have : pointFace hxK ⊔ pointFace hyK ≤ H' :=
      sup_le (singleton_subset_iff.2 (hxyH (Or.inl rfl)))
        (singleton_subset_iff.2 (hxyH (Or.inr rfl)))
    exact (hcle.trans this) hzc

end Factors

/-- **A compact convex set with modular face lattice is the free join of its irreducible
factors** (Corollary 5.4 of the paper, direction modular ⇒ free join; Birkhoff's decomposition
for the lattice, Barker's splitting for the cone). With `factor i` the least face containing the
extreme points of the collinearity class `i`: the classes are finite and at least one, each
factor is nonempty, `K` is the convex hull of the union of the factors, the lifted spans
`span (liftPt '' factor i)` are independent with sum the lifted span of `K`, and each factor has
a modular atomistic face lattice in which any two atoms are related; a factor whose extreme
points coincide is a point, and in a factor two distinct extreme points have a third extreme
point in the least face of the factor containing them. -/
theorem modular_freeJoin (hKc : IsCompact K) (hne : K.Nonempty) [IsModularLattice (Face K)] :
    Finite (Split.atomClasses (Face K)) ∧ Nonempty (Split.atomClasses (Face K)) ∧
      (∀ i : Split.atomClasses (Face K), (factor i).Nonempty) ∧
      K = convexHull ℝ (⋃ i : Split.atomClasses (Face K), factor i) ∧
      iSupIndep (fun i : Split.atomClasses (Face K) => Submodule.span ℝ (liftPt '' factor i)) ∧
      ⨆ i : Split.atomClasses (Face K), Submodule.span ℝ (liftPt '' factor i) =
        Submodule.span ℝ (liftPt '' K) ∧
      (∀ i : Split.atomClasses (Face K), ∀ [Fact (Convex ℝ (factor i))],
        IsModularLattice (Face (factor i)) ∧
        IsAtomistic (Face (factor i)) ∧
        ∀ a b : Face (factor i), IsAtom a → IsAtom b → Split.atomRel a b) ∧
      (∀ i : Split.atomClasses (Face K),
        (∀ x ∈ (factor i).extremePoints ℝ, ∀ y ∈ (factor i).extremePoints ℝ, x = y) →
        ∃ x, factor i = {x}) ∧
      (∀ i : Split.atomClasses (Face K), ∀ x ∈ (factor i).extremePoints ℝ,
        ∀ y ∈ (factor i).extremePoints ℝ, x ≠ y →
        ∃ z ∈ (factor i).extremePoints ℝ, z ≠ x ∧ z ≠ y ∧ z ∈ faceJoin (factor i) {x} {y}) := by
  have := isAtomistic (K := K) hKc
  -- every extreme point lies in the factor of its class
  have hext : K.extremePoints ℝ ⊆ ⋃ i : Split.atomClasses (Face K), factor i := by
    intro x hx
    have hat : IsAtom (pointFace hx) := (isAtom_iff hKc).2 ⟨x, hx, rfl⟩
    exact mem_iUnion.2 ⟨Split.classOf _ hat,
      Split.le_classSup hat (mem_singleton _) (mem_singleton x)⟩
  have hhull : K = convexHull ℝ (⋃ i : Split.atomClasses (Face K), factor i) := by
    refine Subset.antisymm ?_ (convexHull_min (iUnion_subset fun i => (factor_isExtreme i).1)
      hK.out)
    conv_lhs => rw [← exactExt hKc hK.out]
    exact convexHull_mono hext
  refine ⟨inferInstance, ?_, factor_nonempty, hhull, ?_, ?_, ?_, factor_eq_singleton hKc,
    fun i x hx y hy hxy => factor_third_point hKc i hx hy hxy⟩
  · obtain ⟨x, hx⟩ := hKc.extremePoints_nonempty hne
    exact ⟨Split.classOf (pointFace hx) ((isAtom_iff hKc).2 ⟨x, hx, rfl⟩)⟩
  · refine iSupIndep_def.2 fun i => disjoint_iff.2 (eq_bot_iff.2 ?_)
    have hle : (⨆ (j) (_ : j ≠ i), Submodule.span ℝ (liftPt '' factor j)) ≤
        Submodule.span ℝ (liftPt '' ((Split.classSup ({i} : Set _)ᶜ : Face K) : Set V)) :=
      iSup₂_le fun j hj => Submodule.span_mono (image_mono (f := liftPt)
        (Split.classSup_mono (singleton_subset_iff.2 (mem_compl_singleton_iff.2 hj))))
    rw [← span_classSup_inf_span_classSup_compl hKc {i}]
    exact inf_le_inf_left _ hle
  · refine le_antisymm (iSup_le fun i => Submodule.span_mono (image_mono (f := liftPt)
      (factor_isExtreme i).1)) (Submodule.span_le.2 ?_)
    rintro _ ⟨x, hx, rfl⟩
    have hsub : (⋃ i : Split.atomClasses (Face K), factor i) ⊆
        {x : V | liftPt x ∈
          ⨆ i : Split.atomClasses (Face K), Submodule.span ℝ (liftPt '' factor i)} :=
      iUnion_subset fun i y hy =>
        (le_iSup (fun i : Split.atomClasses (Face K) => Submodule.span ℝ (liftPt '' factor i)) i)
        (Submodule.subset_span ⟨y, hy, rfl⟩)
    rw [hhull] at hx
    exact convexHull_min hsub (convex_liftPt_preimage _) hx
  · intro i _
    exact ⟨factor_isModularLattice i, isAtomistic (factor_isCompact hKc i),
      fun a b ha hb => factor_atomRel i ha hb⟩

end ProjectiveFaces.FreeJoin
