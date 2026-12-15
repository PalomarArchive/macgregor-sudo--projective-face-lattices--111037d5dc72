module

public import Mathlib.Order.ModularLattice
public import Mathlib.Order.Atoms

/-!
# The collinearity relation on atoms of a modular lattice

In a modular lattice with a bottom element, call two atoms `a`, `b` related if `a = b` or some
third atom lies below `a ⊔ b`. In the language of projective geometry the atoms are points and
`a ⊔ b` is the line through `a` and `b`; two distinct points are related when their line has a
third point. This file proves that the relation is an equivalence relation on atoms
(`atomRel_equivalence`), and the exchange step used to split a join of atoms by classes
(`atomRel_of_le_sup_of_not_le`).

The equivalence classes are the irreducible components of the associated projective geometry;
compare G. Birkhoff, *Lattice Theory*, revised edition, Amer. Math. Soc. Colloq. Publ. 25 (1948),
the decomposition theorem for complemented modular lattices of finite length.
-/

@[expose] public section

namespace ProjectiveFaces.Split

variable {L : Type*}

section Basic

variable [Lattice L] [OrderBot L]

/-- Two elements `a`, `b` are related if they are equal or a third atom, distinct from both,
lies below `a ⊔ b`. It is used on atoms, where it is the collinearity relation of the associated
projective geometry. -/
def atomRel (a b : L) : Prop :=
  a = b ∨ ∃ c, IsAtom c ∧ c ≠ a ∧ c ≠ b ∧ c ≤ a ⊔ b

theorem atomRel_refl (a : L) : atomRel a a := Or.inl rfl

theorem atomRel_symm {a b : L} (h : atomRel a b) : atomRel b a := by
  rcases h with h | ⟨c, hc, hca, hcb, hle⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨c, hc, hcb, hca, sup_comm a b ▸ hle⟩

/-- For atoms, being below is equality. -/
theorem atom_le_atom_iff {a b : L} (ha : IsAtom a) (hb : IsAtom b) : a ≤ b ↔ a = b :=
  ⟨fun h => (hb.le_iff.mp h).resolve_left ha.1, fun h => h ▸ le_rfl⟩

theorem inf_eq_bot_of_atom_not_le {a x : L} (ha : IsAtom a) (h : ¬ a ≤ x) : a ⊓ x = ⊥ :=
  (ha.le_iff.mp inf_le_left).resolve_right fun h' => h (h' ▸ inf_le_right)

end Basic

section Modular

variable [Lattice L] [OrderBot L] [IsModularLattice L]

/-- In a modular lattice, joining an atom `b` not below `a` gives a cover of `a`. -/
theorem covBy_sup_of_atom {a b : L} (hb : IsAtom b) (h : ¬ b ≤ a) : a ⋖ b ⊔ a := by
  apply covBy_sup_of_inf_covBy_left
  rw [inf_eq_bot_of_atom_not_le hb h]
  exact hb.bot_covBy

/-- The line through two distinct atoms is spanned by `a` and any other atom on it. -/
theorem sup_eq_of_atom_le_sup {a b c : L} (ha : IsAtom a) (hb : IsAtom b) (hc : IsAtom c)
    (hab : a ≠ b) (hcle : c ≤ a ⊔ b) (hca : c ≠ a) : a ⊔ c = a ⊔ b := by
  have hcov : a ⋖ a ⊔ b := by
    rw [sup_comm]
    exact covBy_sup_of_atom hb fun h => hab ((atom_le_atom_iff hb ha).mp h).symm
  rcases hcov.eq_or_eq le_sup_left (sup_le le_sup_left hcle) with h | h
  · exact absurd ((atom_le_atom_iff hc ha).mp (h ▸ le_sup_right)) hca
  · exact h

/-- Two distinct lines through the atom `b` meet exactly in `b`. -/
theorem sup_inf_sup_eq {a b c : L} (ha : IsAtom a) (hb : IsAtom b) (hc : IsAtom c)
    (hab : a ≠ b) (hc' : ¬ c ≤ a ⊔ b) : (a ⊔ b) ⊓ (b ⊔ c) = b := by
  have hbc : b ≠ c := fun h => hc' (h ▸ le_sup_right)
  have hnot : ¬ a ≤ b ⊔ c := by
    intro h
    have := sup_eq_of_atom_le_sup hb hc ha hbc h hab
    exact hc' (by rw [sup_comm a b, this]; exact le_sup_right)
  rw [sup_comm a b, sup_inf_assoc_of_le a (le_sup_left : b ≤ b ⊔ c),
    inf_eq_bot_of_atom_not_le ha hnot, sup_bot_eq]

/-- An element covered by the line through two distinct atoms is an atom. -/
theorem isAtom_of_covBy_sup {p x z : L} (hp : IsAtom p) (hx : IsAtom x) (hpx : p ≠ x)
    (hz : z ⋖ p ⊔ x) : IsAtom z := by
  have hxcov : x ⋖ p ⊔ x := covBy_sup_of_atom hp fun h => hpx ((atom_le_atom_iff hp hx).mp h)
  by_cases hxz : x ≤ z
  · rcases hxcov.eq_or_eq hxz hz.le with h | h
    · exact h ▸ hx
    · exact absurd h hz.lt.ne
  · have hzx : z ⊔ x = p ⊔ x := by
      rcases hz.eq_or_eq le_sup_left (sup_le hz.le le_sup_right) with h | h
      · exact absurd (h ▸ le_sup_right) hxz
      · exact h
    have h1 : x ⋖ x ⊔ z := by rw [sup_comm, hzx]; exact hxcov
    have h2 := inf_covBy_of_covBy_sup_left h1
    rw [inf_eq_bot_of_atom_not_le hx hxz] at h2
    exact bot_covBy_iff.mp h2

/-- The exchange step of the minimal-witness argument: if the atom `p` lies below `x ⊔ Y` for an
atom `x` but not below `Y`, then `p` and `x` are related, the third atom being `(p ⊔ x) ⊓ Y`. -/
theorem atomRel_of_le_sup_of_not_le {p x Y : L} (hp : IsAtom p) (hx : IsAtom x)
    (hpY : ¬ p ≤ Y) (h : p ≤ x ⊔ Y) : atomRel p x := by
  by_cases hpx : p = x
  · exact Or.inl hpx
  have hxY : ¬ x ≤ Y := fun hxY => hpY (h.trans (sup_le hxY le_rfl))
  have hYx : Y ⋖ x ⊔ Y := covBy_sup_of_atom hx hxY
  have hpYeq : p ⊔ Y = x ⊔ Y := by
    rcases hYx.eq_or_eq le_sup_right (sup_le h le_sup_right) with h' | h'
    · exact absurd (h' ▸ le_sup_left) hpY
    · exact h'
  have hjoin : (p ⊔ x) ⊔ Y = x ⊔ Y :=
    le_antisymm (sup_le (sup_le h le_sup_left) le_sup_right)
      (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
  have hcov : Y ⋖ (p ⊔ x) ⊔ Y := hjoin ▸ hYx
  have hq := isAtom_of_covBy_sup hp hx hpx (inf_covBy_of_covBy_sup_right hcov)
  refine Or.inr ⟨(p ⊔ x) ⊓ Y, hq, ?_, ?_, inf_le_left⟩
  · intro he; exact hpY (he ▸ inf_le_right)
  · intro he; exact hxY (he ▸ inf_le_right)

/-- Transitivity of the collinearity relation on atoms of a modular lattice. In the noncollinear
case the third atoms `d ≤ a ⊔ b` and `e ≤ b ⊔ c` span a line meeting `a ⊔ c` in a third atom. -/
theorem atomRel_trans {a b c : L} (ha : IsAtom a) (hb : IsAtom b) (hc : IsAtom c)
    (h1 : atomRel a b) (h2 : atomRel b c) : atomRel a c := by
  rcases h1 with rfl | ⟨d, hd, hda, hdb, hdle⟩
  · exact h2
  rcases h2 with rfl | ⟨e, he, heb, hec, hele⟩
  · exact Or.inr ⟨d, hd, hda, hdb, hdle⟩
  by_cases hac : a = c
  · exact Or.inl hac
  have hab : a ≠ b := by
    rintro rfl
    exact hda ((atom_le_atom_iff hd ha).mp (by simpa using hdle))
  have hbc : b ≠ c := by
    rintro rfl
    exact heb ((atom_le_atom_iff he hb).mp (by simpa using hele))
  by_cases hcol : c ≤ a ⊔ b
  · refine Or.inr ⟨b, hb, Ne.symm hab, hbc, ?_⟩
    rw [sup_eq_of_atom_le_sup ha hb hc hab hcol (Ne.symm hac)]
    exact le_sup_right
  -- the noncollinear case
  have hbac : ¬ b ≤ a ⊔ c := by
    intro h
    have := sup_eq_of_atom_le_sup ha hc hb hac h (Ne.symm hab)
    exact hcol (by rw [this]; exact le_sup_right)
  have hmeet : (a ⊔ b) ⊓ (b ⊔ c) = b := sup_inf_sup_eq ha hb hc hab hcol
  have hcol' : ¬ c ≤ b ⊔ a := by rwa [sup_comm]
  have hmeet' : (b ⊔ a) ⊓ (a ⊔ c) = a := sup_inf_sup_eq hb ha hc (Ne.symm hab) hcol'
  have hde : d ≠ e := by
    intro h
    subst h
    exact hdb ((atom_le_atom_iff hd hb).mp (hmeet ▸ le_inf hdle hele))
  have hdeac : ¬ d ⊔ e ≤ a ⊔ c := by
    intro h
    have : d ≤ (b ⊔ a) ⊓ (a ⊔ c) := le_inf (sup_comm a b ▸ hdle) (le_sup_left.trans h)
    rw [hmeet'] at this
    exact hda ((atom_le_atom_iff hd ha).mp this)
  have hcov : a ⊔ c ⋖ b ⊔ (a ⊔ c) := covBy_sup_of_atom hb hbac
  have hle : (d ⊔ e) ⊔ (a ⊔ c) ≤ b ⊔ (a ⊔ c) := by
    refine sup_le (sup_le ?_ ?_) le_sup_right
    · exact hdle.trans (sup_le (le_sup_left.trans le_sup_right) le_sup_left)
    · exact hele.trans (sup_le le_sup_left (le_sup_right.trans le_sup_right))
  have hcov' : a ⊔ c ⋖ (d ⊔ e) ⊔ (a ⊔ c) := by
    rcases hcov.eq_or_eq le_sup_right hle with h | h
    · exact absurd (h ▸ le_sup_left) hdeac
    · exact h ▸ hcov
  have hq := isAtom_of_covBy_sup hd he hde (inf_covBy_of_covBy_sup_right hcov')
  refine Or.inr ⟨(d ⊔ e) ⊓ (a ⊔ c), hq, ?_, ?_, inf_le_right⟩
  · -- the meet is not `a`
    intro hqa
    have haDE : a ≤ d ⊔ e := hqa ▸ inf_le_left
    have h1 : a ⊔ d = a ⊔ b := sup_eq_of_atom_le_sup ha hb hd hab hdle hda
    have h2 : d ⊔ a = d ⊔ e := sup_eq_of_atom_le_sup hd he ha hde haDE (Ne.symm hda)
    have heab : e ≤ a ⊔ b := by
      rw [← h1, sup_comm, h2]; exact le_sup_right
    exact heb ((atom_le_atom_iff he hb).mp (hmeet ▸ le_inf heab hele))
  · -- the meet is not `c`
    intro hqc
    have hcDE : c ≤ e ⊔ d := sup_comm d e ▸ (hqc ▸ inf_le_left)
    have h1 : c ⊔ e = c ⊔ b := sup_eq_of_atom_le_sup hc hb he (Ne.symm hbc)
      (sup_comm b c ▸ hele) hec
    have h2 : e ⊔ c = e ⊔ d := sup_eq_of_atom_le_sup he hd hc (Ne.symm hde) hcDE (Ne.symm hec)
    have hdbc : d ≤ b ⊔ c := by
      rw [sup_comm b c, ← h1, sup_comm, h2]; exact le_sup_right
    exact hdb ((atom_le_atom_iff hd hb).mp (hmeet ▸ le_inf hdle hdbc))

/-- **Collinearity is an equivalence relation on atoms.** On the atoms of a modular lattice with a
bottom element, the relation "`a = b` or a third atom lies below `a ⊔ b`" is an equivalence
relation (the components of a projective geometry; Birkhoff, *Lattice Theory*). -/
theorem atomRel_equivalence :
    Equivalence (fun a b : {a : L // IsAtom a} => atomRel (a : L) (b : L)) :=
  ⟨fun _ => atomRel_refl _, atomRel_symm,
    fun {a b c} h1 h2 => atomRel_trans a.2 b.2 c.2 h1 h2⟩

end Modular

end ProjectiveFaces.Split
