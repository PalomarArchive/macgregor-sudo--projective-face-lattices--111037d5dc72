module

public import ProjectiveFaces.FreeJoin.Product

/-!
# Satisfiability and boundary checks for the free-join statements

* A point has a modular face lattice; `modular_freeJoin` and the directness theorem apply to it.
* The segment `[0, 1] ⊆ ℝ` is the free join of its endpoints: `freeJoin_faces` applies, and
  `freeJoin_modular_iff` shows that its face lattice is modular.
* The empty set has no atom classes, so the nonemptiness hypothesis of `modular_freeJoin` is
  needed for its conclusion that there is at least one class.
-/

@[expose] public section

namespace ProjectiveFaces.FreeJoin.Checks

open Set Module ProjectiveFaces.Faces ProjectiveFaces.Homogeneous ProjectiveFaces.FreeJoin

theorem fact_convex_singleton (x : ℝ) : Fact (Convex ℝ ({x} : Set ℝ)) := ⟨convex_singleton x⟩

attribute [local instance] fact_convex_singleton

/-- The faces of a one-point set are `∅` and the point. -/
theorem face_point_cases {K : Set ℝ} [Fact (Convex ℝ K)] {x : ℝ} (hK : K = {x}) (F : Face K) :
    F = ⊥ ∨ F = ⊤ := by
  have hsub : (F : Set ℝ) ⊆ {x} := hK ▸ F.2.2.1
  rcases subset_singleton_iff_eq.1 hsub with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext (h.trans hK.symm))

/-- The face lattice of a one-point set is modular. -/
theorem isModularLattice_point {K : Set ℝ} [Fact (Convex ℝ K)] {x : ℝ} (hK : K = {x}) :
    IsModularLattice (Face K) := by
  refine ⟨fun {a} b {c} h => ?_⟩
  rcases face_point_cases hK a with rfl | rfl <;> rcases face_point_cases hK b with rfl | rfl <;>
    rcases face_point_cases hK c with rfl | rfl <;> simp_all

instance : IsModularLattice (Face ({0} : Set ℝ)) := isModularLattice_point rfl

/-- `modular_freeJoin` has satisfiable hypotheses: a point. -/
example : Finite (Split.atomClasses (Face ({0} : Set ℝ))) ∧
    Nonempty (Split.atomClasses (Face ({0} : Set ℝ))) :=
  ⟨(modular_freeJoin isCompact_singleton (singleton_nonempty 0)).1,
    (modular_freeJoin isCompact_singleton (singleton_nonempty 0)).2.1⟩

/-- The directness statement applies to a point, with `A` all classes and `A` empty. -/
example (A : Set (Split.atomClasses (Face ({0} : Set ℝ)))) :
    Submodule.span ℝ (liftPt '' ((Split.classSup A : Face ({0} : Set ℝ)) : Set ℝ)) ⊓
      Submodule.span ℝ (liftPt '' ((Split.classSup Aᶜ : Face ({0} : Set ℝ)) : Set ℝ)) = ⊥ :=
  span_classSup_inf_span_classSup_compl isCompact_singleton A

/-- The atoms of the face lattice of a point: one, the point itself. -/
example : IsAtom (⊤ : Face ({0} : Set ℝ)) :=
  (isAtom_iff isCompact_singleton).2 ⟨0, by simp, rfl⟩

/-! ### The segment as a free join of its endpoints -/

/-- The endpoints of `[0, 1]`. -/
def ends : Fin 2 → Set ℝ := ![{0}, {1}]

theorem ends_convex (i : Fin 2) : Convex ℝ (ends i) := by
  fin_cases i <;> exact convex_singleton _

theorem ends_hull : Icc (0 : ℝ) 1 = convexHull ℝ (⋃ i, ends i) := by
  have : (⋃ i, ends i) = {0, 1} := by
    ext x
    simp [ends, Fin.exists_fin_two, or_comm]
  rw [this, convexHull_pair, segment_eq_Icc zero_le_one]

theorem ends_indep : iSupIndep fun i => Submodule.span ℝ (liftPt '' ends i) := by
  have hli : LinearIndependent ℝ ![liftPt (0 : ℝ), liftPt (1 : ℝ)] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp at h1 h2
    constructor <;> linarith
  convert hli.iSupIndep_span_singleton using 2 with i
  fin_cases i <;> simp [ends]

/-- `freeJoin_faces` has satisfiable hypotheses: the segment `[0, 1]`. -/
noncomputable example : Face (Icc (0 : ℝ) 1) ≃o ∀ i, Face (ends i) :=
  freeJoin_faces ends_convex ends_hull ends_indep

/-- The face lattice of the segment is modular, as the product of two two-element lattices. -/
example : haveI : Fact (Convex ℝ (Icc (0 : ℝ) 1)) := ⟨convex_Icc 0 1⟩
    IsModularLattice (Face (Icc (0 : ℝ) 1)) := by
  have : Fact (Convex ℝ (Icc (0 : ℝ) 1)) := ⟨convex_Icc 0 1⟩
  have : ∀ i, Fact (Convex ℝ (ends i)) := fun i => ⟨ends_convex i⟩
  refine (freeJoin_modular_iff ends_convex ends_hull ends_indep).2 fun i => ?_
  fin_cases i
  · exact isModularLattice_point (x := 0) rfl
  · exact isModularLattice_point (x := 1) rfl

/-! ### The empty set: the nonemptiness hypothesis is needed -/

instance : Fact (Convex ℝ (∅ : Set ℝ)) := ⟨convex_empty⟩

theorem face_empty_subsingleton : Subsingleton (Face (∅ : Set ℝ)) :=
  ⟨fun a b => Subtype.ext ((subset_empty_iff.1 a.2.2.1).trans (subset_empty_iff.1 b.2.2.1).symm)⟩

instance : IsModularLattice (Face (∅ : Set ℝ)) :=
  ⟨fun {_} _ {_} _ => le_of_eq (face_empty_subsingleton.elim _ _)⟩

/-- Without nonemptiness there are no atom classes. -/
example : IsEmpty (Split.atomClasses (Face (∅ : Set ℝ))) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨a, ha, -⟩ := Split.exists_classOf c
  exact ha.1 (Subtype.ext (subset_empty_iff.1 a.2.2.1))

end ProjectiveFaces.FreeJoin.Checks
