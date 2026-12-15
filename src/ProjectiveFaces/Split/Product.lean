module

public import ProjectiveFaces.Split.Witness
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Data.Set.Card

/-!
# Splitting an atomistic modular lattice into its atom classes

Let `L` be a complete, modular, atomistic lattice with the ascending chain condition
(`WellFoundedGT`; it holds whenever `L` has finite height). The collinearity relation on atoms is
an equivalence relation (`atomRel_equivalence`); its classes are `atomClasses L`. With
`factorFlat i` the supremum of the atoms of class `i`:

* there are finitely many classes (`instFiniteAtomClasses`);
* `x ↦ (x ⊓ factorFlat i)ᵢ` is an order isomorphism from `L` onto the product of the intervals
  `Set.Iic (factorFlat i)`, with inverse the supremum (`factorFlats`);
* each interval is again atomistic and modular, and any two of its atoms are related
  (`atomRel_of_isAtom_Iic`); a class with a single atom gives a two-element interval
  (`card_Iic_factorFlat_of_subsingleton`);
* for a set `A` of classes with `F = classSup A` and `G = classSup Aᶜ`: `F ⊓ G = ⊥`, `F ⊔ G = ⊤`,
  `x = (x ⊓ F) ⊔ (x ⊓ G)`, and `D ⊔ G` is a coatom of `L` for each coatom `D` of `Set.Iic F`.

This is the decomposition of a complemented modular lattice of finite length into irreducible
factors: G. Birkhoff, *Lattice Theory*, revised edition, Amer. Math. Soc. Colloq. Publ. 25 (1948).
The proof here goes through minimal witnesses (`le_sSup_atomRel`).
-/

@[expose] public section

namespace ProjectiveFaces.Split

variable (L : Type*)

section Setoid

variable [Lattice L] [OrderBot L] [IsModularLattice L]

/-- The collinearity relation on the atoms of a modular lattice, as a setoid. -/
def atomSetoid : Setoid {a : L // IsAtom a} :=
  ⟨fun a b => atomRel (a : L) (b : L), atomRel_equivalence⟩

/-- The classes of atoms under the collinearity relation. -/
def atomClasses : Type _ := Quotient (atomSetoid L)

variable {L}

/-- The class of an atom. -/
def classOf (a : L) (ha : IsAtom a) : atomClasses L := Quotient.mk (atomSetoid L) ⟨a, ha⟩

theorem classOf_eq_classOf_iff {a b : L} (ha : IsAtom a) (hb : IsAtom b) :
    classOf a ha = classOf b hb ↔ atomRel a b :=
  Quotient.eq (r := atomSetoid L)

theorem exists_classOf (i : atomClasses L) : ∃ a, ∃ ha : IsAtom a, classOf a ha = i := by
  induction i using Quotient.inductionOn with
  | h a => exact ⟨a.1, a.2, rfl⟩

/-- In a class, two distinct atoms have a third atom of the lattice below their join. -/
theorem exists_third_atom {a b : L} (ha : IsAtom a) (hb : IsAtom b)
    (hcls : classOf a ha = classOf b hb) (hne : a ≠ b) :
    ∃ c, IsAtom c ∧ c ≠ a ∧ c ≠ b ∧ c ≤ a ⊔ b :=
  ((classOf_eq_classOf_iff ha hb).mp hcls).resolve_left hne

end Setoid

section Atomistic

variable {L} [CompleteLattice L] [IsAtomistic L]

/-- In an atomistic complete lattice, `x ≤ y` follows from every atom below `x` being below `y`. -/
theorem le_of_forall_atom_le {x y : L}
    (h : ∀ p, IsAtom p → p ≤ x → p ≤ y) : x ≤ y := by
  rw [← sSup_atoms_le_eq x]
  exact sSup_le fun p hp => h p hp.1 hp.2

/-- Every interval `Set.Iic x` of an atomistic complete lattice is atomistic. -/
theorem isAtomistic_Iic (x : L) : IsAtomistic (Set.Iic x) := by
  refine ⟨fun b => ⟨{a | IsAtom a}∩ Set.Iic b, ⟨fun a ha => ha.2, fun u hu => ?_⟩,
    fun a ha => ha.1⟩⟩
  change (b : L) ≤ u
  refine le_of_forall_atom_le fun p hp hpb => ?_
  exact hu ⟨hp.Iic (hpb.trans b.2), hpb⟩

end Atomistic

section Complete

variable {L} [CompleteLattice L] [IsModularLattice L]

/-- The supremum of all atoms whose class lies in the set `A` of classes. -/
def classSup (A : Set (atomClasses L)) : L :=
  sSup {a | ∃ ha : IsAtom a, classOf a ha ∈ A}

/-- The supremum of the atoms of one class: the factor of the class. -/
def factorFlat (i : atomClasses L) : L := classSup {i}

theorem classSup_mono {A B : Set (atomClasses L)} (h : A ⊆ B) : classSup A ≤ classSup B :=
  sSup_le_sSup fun _ ⟨ha, hA⟩ => ⟨ha, h hA⟩

theorem le_classSup {a : L} (ha : IsAtom a) {A : Set (atomClasses L)} (h : classOf a ha ∈ A) :
    a ≤ classSup A :=
  le_sSup ⟨ha, h⟩

variable [WellFoundedGT L]

/-- An atom lies below `classSup A` exactly when its class lies in `A`. -/
theorem atom_le_classSup_iff {p : L} (hp : IsAtom p) {A : Set (atomClasses L)} :
    p ≤ classSup A ↔ classOf p hp ∈ A := by
  refine ⟨fun h => ?_, le_classSup hp⟩
  obtain ⟨s, ⟨hs, hsA⟩, hrel⟩ :=
    exists_atomRel_of_le_sSup (S := {a | ∃ ha : IsAtom a, classOf a ha ∈ A})
      (fun s hs => hs.1) hp h
  rwa [(classOf_eq_classOf_iff hp hs).mpr hrel]

theorem atom_le_factorFlat_iff {p : L} (hp : IsAtom p) {i : atomClasses L} :
    p ≤ factorFlat i ↔ classOf p hp = i :=
  atom_le_classSup_iff hp

theorem classSup_inf_classSup_eq_bot [IsAtomistic L] {A B : Set (atomClasses L)}
    (h : Disjoint A B) : classSup A ⊓ classSup B = ⊥ := by
  refine le_bot_iff.mp (le_of_forall_atom_le fun p hp hle => ?_)
  have hA := (atom_le_classSup_iff hp).mp (hle.trans inf_le_left)
  have hB := (atom_le_classSup_iff hp).mp (hle.trans inf_le_right)
  exact absurd (Set.disjoint_left.mp h hA) (not_not.mpr hB)

/-- The factors are pairwise independent. -/
theorem iSupIndep_factorFlat [IsAtomistic L] : iSupIndep (factorFlat (L := L)) := by
  intro i
  refine disjoint_iff.mpr (le_bot_iff.mp ?_)
  have hle : (⨆ (j) (_ : j ≠ i), factorFlat j) ≤ classSup ({i}ᶜ : Set (atomClasses L)) :=
    iSup₂_le fun j hj =>
      classSup_mono (Set.singleton_subset_iff.mpr (Set.mem_compl_singleton_iff.mpr hj))
  calc factorFlat i ⊓ ⨆ (j) (_ : j ≠ i), factorFlat j
      ≤ classSup {i} ⊓ classSup ({i}ᶜ : Set (atomClasses L)) := inf_le_inf_left _ hle
    _ = ⊥ := classSup_inf_classSup_eq_bot disjoint_compl_right

omit [WellFoundedGT L] in
theorem factorFlat_ne_bot (i : atomClasses L) : factorFlat i ≠ ⊥ := by
  obtain ⟨a, ha, rfl⟩ := exists_classOf i
  exact fun h => ha.1 (le_bot_iff.mp (h ▸ le_classSup ha rfl))

/-- **There are finitely many atom classes**, since the factors are independent and nonzero and
the lattice has the ascending chain condition. -/
instance instFiniteAtomClasses [IsAtomistic L] : Finite (atomClasses L) :=
  WellFoundedGT.finite_of_iSupIndep iSupIndep_factorFlat factorFlat_ne_bot

variable [IsAtomistic L]

omit [WellFoundedGT L] in
theorem classSup_univ : classSup (Set.univ : Set (atomClasses L)) = ⊤ :=
  top_le_iff.mp (le_of_forall_atom_le fun _ hp _ => le_classSup hp (Set.mem_univ _))

omit [WellFoundedGT L] in
theorem iSup_inf_factorFlat (x : L) : ⨆ i, x ⊓ factorFlat i = x := by
  refine le_antisymm (iSup_le fun _ => inf_le_left) (le_of_forall_atom_le fun p hp hpx => ?_)
  exact (le_inf hpx (le_classSup hp rfl)).trans (le_iSup (fun i => x ⊓ factorFlat i) _)

theorem iSup_factorFlat_inf (y : ∀ i : atomClasses L, Set.Iic (factorFlat i))
    (i : atomClasses L) : (⨆ j, (y j : L)) ⊓ factorFlat i = y i := by
  refine le_antisymm (le_of_forall_atom_le fun p hp hle => ?_) (le_inf (le_iSup (fun j => (y j : L)) i) (y i).2)
  have hpi : classOf p hp = i := (atom_le_factorFlat_iff hp).mp (hle.trans inf_le_right)
  set S : Set L := {a | IsAtom a ∧ ∃ j, a ≤ y j}
  have hS : ⨆ j, (y j : L) = sSup S := by
    refine le_antisymm (iSup_le fun j => ?_) (sSup_le fun a ⟨_, j, hj⟩ => hj.trans (le_iSup (fun j => (y j : L)) j))
    rw [← sSup_atoms_le_eq (y j : L)]
    exact sSup_le_sSup fun a ha => ⟨ha.1, j, ha.2⟩
  have h1 := le_sSup_atomRel (S := S) (fun s hs => hs.1) hp (hS ▸ hle.trans inf_le_left)
  refine h1.trans (sSup_le fun s ⟨⟨hs, j, hsj⟩, hrel⟩ => ?_)
  have hsj' : classOf s hs = j := (atom_le_factorFlat_iff hs).mp (hsj.trans (y j).2)
  have : classOf p hp = classOf s hs := (classOf_eq_classOf_iff hp hs).mpr hrel
  rw [← hpi, this, hsj']
  exact hsj

/-- **Product decomposition.** The map `x ↦ (x ⊓ factorFlat i)ᵢ` is an order isomorphism from `L`
onto the product of the intervals below the factors; its inverse is the supremum. -/
def factorFlats : L ≃o ∀ i : atomClasses L, Set.Iic (factorFlat i) where
  toFun x i := ⟨x ⊓ factorFlat i, inf_le_right⟩
  invFun y := ⨆ i, (y i : L)
  left_inv x := iSup_inf_factorFlat x
  right_inv y := funext fun i => Subtype.ext (iSup_factorFlat_inf y i)
  map_rel_iff' {x y} := by
    constructor
    · intro h
      rw [← iSup_inf_factorFlat x, ← iSup_inf_factorFlat y]
      exact iSup_mono fun i => h i
    · intro h i
      exact inf_le_inf_right _ h

@[simp] theorem factorFlats_apply_coe (x : L) (i : atomClasses L) :
    (factorFlats x i : L) = x ⊓ factorFlat i := rfl

@[simp] theorem factorFlats_symm_apply (y : ∀ i : atomClasses L, Set.Iic (factorFlat i)) :
    factorFlats.symm y = ⨆ i, (y i : L) := rfl

omit [IsAtomistic L] in
/-- **Each factor is irreducible**: any two atoms of `Set.Iic (factorFlat i)` are related. -/
theorem atomRel_of_isAtom_Iic {i : atomClasses L} {a b : Set.Iic (factorFlat i)}
    (ha : IsAtom a) (hb : IsAtom b) : atomRel a b := by
  have ha' := ha.of_isAtom_coe_Iic
  have hb' := hb.of_isAtom_coe_Iic
  have hcls : classOf (a : L) ha' = classOf (b : L) hb' := by
    rw [(atom_le_factorFlat_iff ha').mp a.2, (atom_le_factorFlat_iff hb').mp b.2]
  rcases (classOf_eq_classOf_iff ha' hb').mp hcls with h | ⟨c, hc, hca, hcb, hle⟩
  · exact Or.inl (Subtype.ext h)
  · have hci : c ≤ factorFlat i := hle.trans (sup_le a.2 b.2)
    refine Or.inr ⟨⟨c, hci⟩, hc.Iic hci, fun h => hca (congrArg Subtype.val h),
      fun h => hcb (congrArg Subtype.val h), ?_⟩
    exact hle

/-- A class consisting of a single atom `a` has factor `a`. -/
theorem factorFlat_eq_of_subsingleton {a : L} (ha : IsAtom a)
    (h : ∀ b (hb : IsAtom b), classOf b hb = classOf a ha → b = a) :
    factorFlat (classOf a ha) = a := by
  refine le_antisymm (le_of_forall_atom_le fun p hp hle => ?_) (le_classSup ha rfl)
  exact (h p hp ((atom_le_factorFlat_iff hp).mp hle)).le

/-- **A one-atom class gives a two-element interval.** -/
theorem card_Iic_factorFlat_of_subsingleton {a : L} (ha : IsAtom a)
    (h : ∀ b (hb : IsAtom b), classOf b hb = classOf a ha → b = a) :
    Nat.card (Set.Iic (factorFlat (classOf a ha))) = 2 := by
  rw [factorFlat_eq_of_subsingleton ha h, ha.Iic_eq, Nat.card_coe_set_eq,
    Set.ncard_pair ha.1.symm]

/-! ### Complement form -/

theorem classSup_inf_classSup_compl (A : Set (atomClasses L)) :
    classSup A ⊓ classSup Aᶜ = ⊥ :=
  classSup_inf_classSup_eq_bot disjoint_compl_right

omit [WellFoundedGT L] in
theorem classSup_sup_classSup_compl (A : Set (atomClasses L)) :
    classSup A ⊔ classSup Aᶜ = ⊤ := by
  refine top_le_iff.mp (le_of_forall_atom_le fun p hp _ => ?_)
  by_cases hA : classOf p hp ∈ A
  · exact (le_classSup hp hA).trans le_sup_left
  · exact (le_classSup hp (Set.mem_compl hA)).trans le_sup_right

omit [WellFoundedGT L] in
theorem inf_sup_inf_classSup_compl (A : Set (atomClasses L)) (x : L) :
    (x ⊓ classSup A) ⊔ (x ⊓ classSup Aᶜ) = x := by
  refine le_antisymm (sup_le inf_le_left inf_le_left) (le_of_forall_atom_le fun p hp hpx => ?_)
  by_cases hA : classOf p hp ∈ A
  · exact (le_inf hpx (le_classSup hp hA)).trans le_sup_left
  · exact (le_inf hpx (le_classSup hp (Set.mem_compl hA))).trans le_sup_right

/-- The supremum of the atoms in the classes of `A` is the supremum of the factors in `A`. -/
theorem classSup_eq_iSup (A : Set (atomClasses L)) :
    classSup A = ⨆ i ∈ A, factorFlat i := by
  refine le_antisymm (le_of_forall_atom_le fun p hp hle => ?_)
    (iSup₂_le fun i hi => classSup_mono (Set.singleton_subset_iff.mpr hi))
  exact (le_classSup hp rfl).trans
    (le_iSup₂ (f := fun i (_ : i ∈ A) => factorFlat i) _ ((atom_le_classSup_iff hp).mp hle))

/-- **Extended coatoms.** If `D` is covered by `F = classSup A`, then `D ⊔ classSup Aᶜ` is a
coatom of `L`. -/
theorem isCoatom_sup_classSup_compl {A : Set (atomClasses L)} {D : L}
    (hD : D ⋖ classSup A) : IsCoatom (D ⊔ classSup Aᶜ) := by
  have hmeet : classSup A ⊓ (D ⊔ classSup Aᶜ) = D := by
    rw [inf_comm, sup_inf_assoc_of_le _ hD.le, inf_comm, classSup_inf_classSup_compl,
      sup_bot_eq]
  have h := covBy_sup_of_inf_covBy_left (hmeet ▸ hD)
  have htop : classSup A ⊔ (D ⊔ classSup Aᶜ) = ⊤ := by
    rw [← top_le_iff, ← classSup_sup_classSup_compl A]
    exact sup_le le_sup_left (le_sup_right.trans le_sup_right)
  rw [htop] at h
  exact covBy_top_iff.mp h

/-- Form of `isCoatom_sup_classSup_compl` for a coatom of the interval `Set.Iic (classSup A)`. -/
theorem isCoatom_sup_classSup_compl_of_isCoatom_Iic {A : Set (atomClasses L)}
    {D : Set.Iic (classSup A)} (hD : IsCoatom D) : IsCoatom ((D : L) ⊔ classSup Aᶜ) := by
  refine isCoatom_sup_classSup_compl ⟨lt_of_le_of_ne D.2 fun h => hD.1 (Subtype.ext h), ?_⟩
  intro c hDc hcF
  have := hD.2 ⟨c, hcF.le⟩ hDc
  exact hcF.ne (congrArg Subtype.val this)

end Complete

end ProjectiveFaces.Split
