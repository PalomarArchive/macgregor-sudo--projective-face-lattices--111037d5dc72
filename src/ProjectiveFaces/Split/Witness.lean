module

public import ProjectiveFaces.Split.Atoms
public import Mathlib.Order.CompactlyGenerated.Basic

/-!
# Minimal witnesses: an atom below a join of atoms lies below the join of its own class

Let `L` be a complete modular lattice satisfying the ascending chain condition (`WellFoundedGT`;
this holds in particular when `L` has finite height). If an atom `p` lies below the supremum of a
set `S` of atoms, it already lies below the supremum of those members of `S` that are related to
`p` (`le_sSup_atomRel`, and its two-sided form `productJoinIff`).

The proof chooses an inclusion-minimal finite subset `T ⊆ S` whose join lies above `p`. For
`x ∈ T` and `Y` the join of the rest, the exchange step `atomRel_of_le_sup_of_not_le` gives the
third atom `(p ⊔ x) ⊓ Y`, so every member of `T` is related to `p`.
-/

@[expose] public section

namespace ProjectiveFaces.Split

variable {L : Type*} [CompleteLattice L] [IsModularLattice L]

/-- Finite form: an atom below the join of a finite set of atoms is below the join of the members
related to it. -/
theorem le_finsetSup_atomRel (T : Finset L) (hT : ∀ t ∈ T, IsAtom t) {p : L} (hp : IsAtom p)
    (h : p ≤ T.sup id) : p ≤ sSup {t | t ∈ T ∧ atomRel p t} := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
    by_cases hmin : ∃ x ∈ T, p ≤ (T.erase x).sup id
    · obtain ⟨x, hx, hle⟩ := hmin
      refine (ih (T.erase x) (Finset.erase_ssubset hx)
        (fun t ht => hT t (Finset.mem_of_mem_erase ht)) hle).trans (sSup_le_sSup ?_)
      exact fun t ht => ⟨Finset.mem_of_mem_erase ht.1, ht.2⟩
    · push Not at hmin
      have hrel : ∀ x ∈ T, atomRel p x := by
        intro x hx
        have h' : p ≤ x ⊔ (T.erase x).sup id := by
          rwa [← Finset.insert_erase hx, Finset.sup_insert, id] at h
        exact atomRel_of_le_sup_of_not_le hp (hT x hx) (hmin x hx) h'
      refine h.trans (Finset.sup_le fun t ht => le_sSup ⟨ht, hrel t ht⟩)

variable [WellFoundedGT L]

/-- **Minimal witness.** In a complete modular lattice with the ascending chain condition, an atom
below the supremum of a set of atoms lies below the supremum of those members related to it. -/
theorem le_sSup_atomRel {S : Set L} (hS : ∀ s ∈ S, IsAtom s) {p : L} (hp : IsAtom p)
    (h : p ≤ sSup S) : p ≤ sSup {s | s ∈ S ∧ atomRel p s} := by
  obtain ⟨T, hTS, hT⟩ := WellFoundedGT.isSupFiniteCompact (α := L) S
  have h1 := le_finsetSup_atomRel T (fun t ht => hS t (hTS ht)) hp (hT ▸ h)
  exact h1.trans (sSup_le_sSup fun t ht => ⟨hTS ht.1, ht.2⟩)

/-- Two-sided form of `le_sSup_atomRel`: an atom lies below the join of a set of atoms if and only
if it lies below the join of the members in its own class. -/
theorem productJoinIff {S : Set L} (hS : ∀ s ∈ S, IsAtom s) {p : L} (hp : IsAtom p) :
    p ≤ sSup S ↔ p ≤ sSup {s | s ∈ S ∧ atomRel p s} :=
  ⟨le_sSup_atomRel hS hp, fun h => h.trans (sSup_le_sSup fun _ hs => hs.1)⟩

/-- An atom below the join of a set of atoms is related to some member of the set. -/
theorem exists_atomRel_of_le_sSup {S : Set L} (hS : ∀ s ∈ S, IsAtom s) {p : L} (hp : IsAtom p)
    (h : p ≤ sSup S) : ∃ s ∈ S, atomRel p s := by
  by_contra hne
  push Not at hne
  have h1 := le_sSup_atomRel hS hp h
  have : {s | s ∈ S ∧ atomRel p s} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun s hs => hne s hs.1 hs.2
  rw [this, sSup_empty] at h1
  exact hp.1 (le_bot_iff.mp h1)

end ProjectiveFaces.Split
