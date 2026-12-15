module

public import ProjectiveFaces.Incidence
public import ProjectiveFaces.Split

/-!
# Irreducible modular atomistic lattices of finite height are projective geometries

Let `L` be a complete, modular, atomistic lattice of finite height in which any two atoms are
related (equal, or a third atom lies below their join). Take the atoms of `L` as points and, for
two distinct atoms `a, b`, the set of atoms below `a ⊔ b` as a line (`atomLines`). These points
and lines form a projective space in the sense of `ProjectiveFacesTargets.IsProjectiveSpace`:
two distinct points lie on a unique line, every line has at least three points, and Veblen's
axiom holds. The map sending `x` to the set of atoms below `x` is an order isomorphism from `L`
onto the flats (`belowIso`), so the projective dimension is the height of `⊤` minus one
(`projective_of_irreducible`).

This is the classical correspondence between irreducible complemented modular lattices of finite
length and projective geometries: G. Birkhoff, *Lattice Theory*, revised edition, Amer. Math.
Soc. Colloq. Publ. 25 (1948), Chapter VIII (projective geometries and modular lattices); see also
P. Crawley and R. P. Dilworth, *Algebraic Theory of Lattices* (1973), Chapter 13.
-/

@[expose] public section

namespace ProjectiveFaces.Modular

set_option linter.unusedSectionVars false

open Set Order ProjectiveFacesTargets ProjectiveFaces.Incidence ProjectiveFaces.Split

variable {L : Type} [CompleteLattice L]

/-- The atoms of `L`: the points of the associated geometry. -/
abbrev Pt (L : Type) [CompleteLattice L] : Type := {a : L // IsAtom a}

/-- The atoms below `x`. -/
def below (x : L) : Set (Pt L) := {p | (p : L) ≤ x}

/-- The lines of the associated geometry: for distinct atoms `a, b`, the atoms below `a ⊔ b`. -/
def atomLines (L : Type) [CompleteLattice L] : Set (Set (Pt L)) :=
  {S | ∃ a b : Pt L, a ≠ b ∧ S = below ((a : L) ⊔ b)}

theorem mem_below {x : L} {p : Pt L} : p ∈ below x ↔ (p : L) ≤ x := Iff.rfl

theorem pt_ne {a b : Pt L} (h : a ≠ b) : (a : L) ≠ b := fun e => h (Subtype.ext e)

section Modular

variable [IsModularLattice L] [IsAtomistic L]

/-- Two distinct atoms below the join of two distinct atoms `c, d` have join `c ⊔ d`. -/
theorem sup_eq_of_le_sup {a b c d : L} (ha : IsAtom a) (hb : IsAtom b) (hc : IsAtom c)
    (hd : IsAtom d) (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≤ c ⊔ d) (hbc : b ≤ c ⊔ d) :
    a ⊔ b = c ⊔ d := by
  by_cases h : a = c
  · subst h
    exact sup_eq_of_atom_le_sup ha hd hb hcd hbc (Ne.symm hab)
  · have h1 : c ⊔ a = c ⊔ d := sup_eq_of_atom_le_sup hc hd ha hcd hac h
    have h2 : a ⊔ b = a ⊔ c :=
      sup_eq_of_atom_le_sup ha hc hb h (by rw [sup_comm, h1]; exact hbc) (Ne.symm hab)
    rw [h2, sup_comm, h1]

theorem line_eq_below {M : Set (Pt L)} (hM : M ∈ atomLines L) {a b : Pt L} (hab : a ≠ b)
    (ha : a ∈ M) (hb : b ∈ M) : M = below ((a : L) ⊔ b) := by
  obtain ⟨c, d, hcd, rfl⟩ := hM
  rw [sup_eq_of_le_sup a.2 b.2 c.2 d.2 (pt_ne hab) (pt_ne hcd) ha hb]

theorem below_mem_atomLines {a b : Pt L} (hab : a ≠ b) : below ((a : L) ⊔ b) ∈ atomLines L :=
  ⟨a, b, hab, rfl⟩

/-- The set of atoms below any element is a flat. -/
theorem isFlat_below (x : L) : IsFlat (atomLines L) (below x) := by
  intro a ha b hb hab M hM haM hbM
  rw [line_eq_below hM hab haM hbM]
  intro p hp
  exact le_trans hp (sup_le ha hb)

variable (hfin : height (⊤ : L) ≠ ⊤)
include hfin

/-- If an atom `q ≠ a` lies below `a ⊔ y`, then some atom below `y` lies below
`q ⊔ a` (modular rank identity). -/
theorem exists_atom_le_inf {q a y : L} (hq : IsAtom q) (ha : IsAtom a) (hqa : q ≠ a)
    (hle : q ≤ a ⊔ y) : ∃ r, IsAtom r ∧ r ≤ y ∧ r ≤ q ⊔ a := by
  have hh := height_ne_top' hfin
  have h1 := rankFormula (q ⊔ a) y (hh _)
  have hj : q ⊔ a ⊔ y = a ⊔ y := by
    apply le_antisymm
    · exact sup_le (sup_le hle le_sup_left) le_sup_right
    · exact sup_le (le_trans le_sup_right le_sup_left) le_sup_right
  rw [hj, rank_atom_sup_atom hq ha hqa (hh _)] at h1
  have h2 : rank (a ⊔ y) ≤ rank y + 1 := by
    rw [sup_comm]; exact rank_sup_atom_le ha (hh _)
  have hne : (q ⊔ a) ⊓ y ≠ ⊥ := by
    intro h0
    rw [h0, Incidence.rank_bot] at h1
    omega
  rcases eq_bot_or_exists_atom_le ((q ⊔ a) ⊓ y) with h0 | ⟨r, hr, hrle⟩
  · exact absurd h0 hne
  · exact ⟨r, hr, le_trans hrle inf_le_right, le_trans hrle inf_le_left⟩

/-- Veblen's axiom in the lattice: if the lines `ab` and `ce` meet, so do `ac` and `be`. -/
theorem veblen {a b c e p : L} (ha : IsAtom a) (hb : IsAtom b) (hc : IsAtom c) (he : IsAtom e)
    (hp : IsAtom p) (hab : a ≠ b) (hce : c ≠ e) (hac : a ≠ c) (hbe : b ≠ e)
    (hp1 : p ≤ a ⊔ b) (hp2 : p ≤ c ⊔ e) : ∃ q, IsAtom q ∧ q ≤ a ⊔ c ∧ q ≤ b ⊔ e := by
  have hh := height_ne_top' hfin
  have h1 := rankFormula (a ⊔ b) (c ⊔ e) (hh _)
  have h2 := rankFormula (a ⊔ c) (b ⊔ e) (hh _)
  rw [rank_atom_sup_atom ha hb hab (hh _), rank_atom_sup_atom hc he hce (hh _)] at h1
  rw [rank_atom_sup_atom ha hc hac (hh _), rank_atom_sup_atom hb he hbe (hh _)] at h2
  have hj : a ⊔ c ⊔ (b ⊔ e) = a ⊔ b ⊔ (c ⊔ e) := by
    simp only [sup_assoc, sup_left_comm]
  have hpos : (a ⊔ b) ⊓ (c ⊔ e) ≠ ⊥ := by
    intro h0
    have : p ≤ (a ⊔ b) ⊓ (c ⊔ e) := le_inf hp1 hp2
    rw [h0] at this
    exact hp.1 (le_bot_iff.1 this)
  have hr1 : rank ((a ⊔ b) ⊓ (c ⊔ e)) ≠ 0 := fun h0 => hpos ((rank_eq_zero_iff (hh _)).1 h0)
  have hne : (a ⊔ c) ⊓ (b ⊔ e) ≠ ⊥ := by
    intro h0
    rw [h0, Incidence.rank_bot, hj] at h2
    omega
  rcases eq_bot_or_exists_atom_le ((a ⊔ c) ⊓ (b ⊔ e)) with h0 | ⟨q, hq, hqle⟩
  · exact absurd h0 hne
  · exact ⟨q, hq, le_trans hqle inf_le_left, le_trans hqle inf_le_right⟩

omit hfin in
/-- The points and lines of an irreducible modular lattice of finite height form a projective
space. Irreducibility (`atomRel`, from `ProjectiveFaces.Split`) gives a third point on each
line. -/
theorem isProjectiveSpace_atomLines (hfin : height (⊤ : L) ≠ ⊤)
    (hirr : ∀ a b : L, IsAtom a → IsAtom b → atomRel a b) :
    IsProjectiveSpace (atomLines L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    refine ⟨below ((a : L) ⊔ b), ⟨below_mem_atomLines hab, le_sup_left, le_sup_right⟩, ?_⟩
    rintro M ⟨hM, haM, hbM⟩
    exact line_eq_below hM hab haM hbM
  · rintro M ⟨a, b, hab, rfl⟩
    rcases hirr a b a.2 b.2 with h | ⟨c, hc, hca, hcb, hcle⟩
    · exact absurd h (pt_ne hab)
    · refine ⟨a, b, ⟨c, hc⟩, le_sup_left, le_sup_right, hcle, hab, ?_, ?_⟩
      · intro h; exact hca (congrArg Subtype.val h).symm
      · intro h; exact hcb (congrArg Subtype.val h).symm
  · intro a b c e hab hac hae hbc hbe hce L₁ hL₁ L₂ hL₂ ha₁ hb₁ hc₂ he₂ hmeet L₃ hL₃ L₄ hL₄
      ha₃ hc₃ hb₄ he₄
    rw [line_eq_below hL₁ hab ha₁ hb₁] at hmeet
    rw [line_eq_below hL₂ hce hc₂ he₂] at hmeet
    rw [line_eq_below hL₃ hac ha₃ hc₃, line_eq_below hL₄ hbe hb₄ he₄]
    obtain ⟨p, hp1, hp2⟩ := hmeet
    obtain ⟨q, hq, hq1, hq2⟩ := veblen hfin a.2 b.2 c.2 e.2 p.2 (pt_ne hab) (pt_ne hce)
      (pt_ne hac) (pt_ne hbe) hp1 hp2
    exact ⟨⟨q, hq⟩, hq1, hq2⟩

/-- A flat consists of all atoms below the join of its points. -/
theorem mem_of_le_sSup {S : Set (Pt L)} (hS : IsFlat (atomLines L) S) {q : Pt L}
    (hq : (q : L) ≤ sSup (Subtype.val '' S)) : q ∈ S := by
  classical
  have := wellFoundedGT_of_height hfin
  obtain ⟨t, hts, heq⟩ := WellFoundedGT.isSupFiniteCompact (Subtype.val '' S)
  rw [heq] at hq
  suffices key : ∀ t : Finset L, (↑t : Set L) ⊆ Subtype.val '' S →
      ∀ q : Pt L, (q : L) ≤ t.sup id → q ∈ S from key t hts q hq
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _ q hq
    simp only [Finset.sup_empty] at hq
    exact absurd (le_bot_iff.1 hq) q.2.1
  | insert a t _ ih =>
    intro hts q hq
    have hts' : (↑t : Set L) ⊆ Subtype.val '' S :=
      fun x hx => hts (Finset.mem_coe.2 (Finset.mem_insert_of_mem hx))
    obtain ⟨a', ha'S, rfl⟩ := hts (Finset.mem_coe.2 (Finset.mem_insert_self a t))
    rw [Finset.sup_insert, id] at hq
    by_cases hqy : (q : L) ≤ t.sup id
    · exact ih hts' q hqy
    by_cases hqa : q = a'
    · rw [hqa]; exact ha'S
    obtain ⟨r, hr, hry, hrq⟩ :=
      exists_atom_le_inf hfin q.2 a'.2 (pt_ne hqa) hq
    have hrS : (⟨r, hr⟩ : Pt L) ∈ S := ih hts' ⟨r, hr⟩ hry
    have hra : (⟨r, hr⟩ : Pt L) ≠ a' := by
      intro h
      apply hqy
      have : (a' : L) ≤ t.sup id := by rw [← h]; exact hry
      exact le_trans hq (sup_le this le_rfl)
    have hsup : (a' : L) ⊔ r = (a' : L) ⊔ (q : L) :=
      sup_eq_of_atom_le_sup a'.2 q.2 hr (Ne.symm (pt_ne hqa)) (by rw [sup_comm]; exact hrq)
        (fun h => hra (Subtype.ext h))
    have hline := hS a' ha'S ⟨r, hr⟩ hrS (Ne.symm hra) _ (below_mem_atomLines (Ne.symm hra))
      (le_sup_left : (a' : L) ≤ (a' : L) ⊔ r) (le_sup_right : r ≤ (a' : L) ⊔ r)
    apply hline
    show (q : L) ≤ (a' : L) ⊔ r
    rw [hsup]; exact le_sup_right

/-- `x ↦` the atoms below `x`, an order isomorphism from `L` onto the flats of `atomLines L`. -/
noncomputable def belowIso : L ≃o Flat (atomLines L) where
  toFun x := ⟨below x, isFlat_below x⟩
  invFun S := sSup (Subtype.val '' S.1)
  left_inv x := by
    have : Subtype.val '' below x = {a | IsAtom a ∧ a ≤ x} := by
      ext a
      constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨p.2, hp⟩
      · rintro ⟨ha, hax⟩; exact ⟨⟨a, ha⟩, hax, rfl⟩
    simp only
    rw [this, sSup_atoms_le_eq]
  right_inv S := by
    apply Subtype.ext
    ext q
    exact ⟨fun hq => mem_of_le_sSup hfin S.2 hq, fun hq => le_sSup ⟨q, hq, rfl⟩⟩
  map_rel_iff' := by
    intro x y
    show below x ⊆ below y ↔ x ≤ y
    constructor
    · intro h
      exact le_of_forall_atom_le fun p hp hpx => h (show (⟨p, hp⟩ : Pt L) ∈ below x from hpx)
    · intro h p hp
      exact le_trans hp h

omit hfin in
/-- **Irreducible modular atomistic lattices are projective geometries.** If `⊤` has height
`r + 1` and any two atoms are related, the atoms and the lines `atomLines L` form a projective
space of projective dimension `r` whose flats are order-isomorphic to `L`.
(Birkhoff, *Lattice Theory*, 1948, Chapter VIII.) -/
theorem projective_of_irreducible {r : ℕ} (hr : height (⊤ : L) = r + 1)
    (hirr : ∀ a b : L, IsAtom a → IsAtom b → atomRel a b) :
    IsProjectiveSpace (atomLines L) ∧ HasProjDim (atomLines L) r ∧
      Nonempty (Flat (atomLines L) ≃o L) := by
  have hfin : height (⊤ : L) ≠ ⊤ := by rw [hr]; exact ENat.natCast_ne_top _
  refine ⟨isProjectiveSpace_atomLines hfin hirr, ?_, ⟨(belowIso hfin).symm⟩⟩
  rw [hasProjDim_iff_height, ← (belowIso hfin).map_top, height_orderIso, hr]

end Modular

end ProjectiveFaces.Modular
