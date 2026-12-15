module

public import ProjectiveFaces.Split.Product
public import Mathlib.Data.Fintype.Card

/-!
# Non-vacuity and degenerate cases for the atom-class splitting

The hypotheses (complete, modular, atomistic, ascending chain condition) hold for the Boolean
lattice `Set (Fin 2)`, whose two atoms lie in different classes; the trivial lattice `Unit` has no
atoms and no classes, and its decomposition is the empty product.
-/

@[expose] public section

namespace ProjectiveFaces.Split.Checks

open ProjectiveFaces.Split

/-- The hypotheses are jointly satisfiable: all main statements instantiate at `Set (Fin 2)`. -/
noncomputable example : Set (Fin 2) ≃o ∀ i : atomClasses (Set (Fin 2)), Set.Iic (factorFlat i) :=
  factorFlats

example : Finite (atomClasses (Set (Fin 2))) := inferInstance

theorem isAtom_singleton (x : Fin 2) : IsAtom ({x} : Set (Fin 2)) :=
  Set.isAtom_iff.mpr ⟨x, rfl⟩

/-- In the Boolean lattice the two atoms are unrelated: there is no third point on their line,
so the lattice splits into two classes. -/
theorem not_atomRel_zero_one : ¬ atomRel ({0} : Set (Fin 2)) {1} := by
  rintro (h | ⟨c, hc, hc0, hc1, hle⟩)
  · exact absurd (Set.singleton_eq_singleton_iff.mp h) (by decide)
  · obtain ⟨x, rfl⟩ := Set.isAtom_iff.mp hc
    have hx : x ∈ ({0} ⊔ {1} : Set (Fin 2)) := hle rfl
    rcases hx with hx | hx
    · exact hc0 (by rw [Set.mem_singleton_iff.mp hx])
    · exact hc1 (by rw [Set.mem_singleton_iff.mp hx])

example : classOf ({0} : Set (Fin 2)) (isAtom_singleton 0) ≠
    classOf ({1} : Set (Fin 2)) (isAtom_singleton 1) := fun h =>
  not_atomRel_zero_one ((classOf_eq_classOf_iff _ _).mp h)

/-- A one-atom class gives a two-element interval, instantiated at the Boolean lattice. -/
example : Nat.card (Set.Iic (factorFlat (classOf ({0} : Set (Fin 2)) (isAtom_singleton 0)))) = 2 := by
  refine card_Iic_factorFlat_of_subsingleton _ fun b hb hcls => ?_
  obtain ⟨x, rfl⟩ := Set.isAtom_iff.mp hb
  fin_cases x
  · rfl
  · exact absurd ((classOf_eq_classOf_iff _ _).mp hcls) fun h =>
      not_atomRel_zero_one (atomRel_symm h)

/-- Degenerate case: the trivial lattice has no atom classes. -/
example : IsEmpty (atomClasses Unit) :=
  ⟨fun i => by
    obtain ⟨a, ha, -⟩ := exists_classOf i
    exact ha.1 (Subsingleton.elim _ _)⟩

/-- Degenerate case: for the trivial lattice the decomposition is onto the empty product. -/
noncomputable example : Unit ≃o ∀ i : atomClasses Unit, Set.Iic (factorFlat i) := factorFlats

end ProjectiveFaces.Split.Checks
