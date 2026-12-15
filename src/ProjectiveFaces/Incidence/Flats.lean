module

public import ProjectiveFaces.Canonical.Incidence
public import Mathlib.Order.ModularLattice
public import Mathlib.Order.Atoms

/-!
# The lattice of flats of a projective space

For a projective space given by points `P` and lines `ℒ` (`IsProjectiveSpace ℒ`), the flats
(`IsFlat ℒ`) are closed under arbitrary intersections, so they form a complete lattice with meet
the intersection. This file proves:

* every line is a flat, singletons and the empty set are flats;
* `pj a b`, the flat spanned by two points (the line through them, or `{a}` when `a = b`);
* Pasch's form of Veblen's axiom (`pasch`);
* the join of two nonempty flats is the union of the joining lines of their points
  (`coe_sup_of_nonempty`), the classical description going back to Veblen and Young;
* the lattice is atomistic, its atoms are the singletons, and it is modular
  (`isModularLattice`).

Reference: O. Veblen and J. W. Young, *Projective geometry*, vol. I, Ginn 1910, Chapter I,
Theorems 9–12; F. Buekenhout (ed.), *Handbook of incidence geometry*, North-Holland 1995,
Chapter 2 (linear subspaces of a projective space form a modular geometric lattice).
-/

@[expose] public section

namespace ProjectiveFaces.Incidence

open Set ProjectiveFacesTargets

variable {P : Type} {ℒ : Set (Set P)}

/-! ### The flat spanned by two points -/

/-- The flat spanned by two points: the line through `a` and `b` when they are distinct, and
`{a}` when they are equal. -/
def pj (ℒ : Set (Set P)) (a b : P) : Set P :=
  insert a {x | a ≠ b ∧ ∃ L ∈ ℒ, a ∈ L ∧ b ∈ L ∧ x ∈ L}

theorem mem_pj_left {a b : P} : a ∈ pj ℒ a b := mem_insert _ _

@[simp] theorem pj_self (a : P) : pj ℒ a a = {a} := by
  ext x; simp [pj]

/-- Every line is a flat. -/
theorem isFlat_of_mem (hP : IsProjectiveSpace ℒ) {L : Set P} (hL : L ∈ ℒ) : IsFlat ℒ L := by
  intro a ha b hb hab L' hL' ha' hb'
  have := (hP.1 a b hab).unique ⟨hL', ha', hb'⟩ ⟨hL, ha, hb⟩
  exact this ▸ subset_rfl

theorem isFlat_singleton (p : P) : IsFlat ℒ {p} := by
  intro a ha b hb hab
  exact absurd ((mem_singleton_iff.1 ha).trans (mem_singleton_iff.1 hb).symm) hab

theorem isFlat_empty : IsFlat ℒ (∅ : Set P) := by
  intro a ha; exact absurd ha (notMem_empty a)

theorem isFlat_univ : IsFlat ℒ (univ : Set P) := by
  intro _ _ _ _ _ _ _ _ _; exact subset_univ _

theorem isFlat_sInter {S : Set (Set P)} (hS : ∀ T ∈ S, IsFlat ℒ T) : IsFlat ℒ (⋂₀ S) := by
  intro a ha b hb hab L hL haL hbL
  exact subset_sInter fun T hT => hS T hT a (ha T hT) b (hb T hT) hab L hL haL hbL

theorem pj_eq_line (hP : IsProjectiveSpace ℒ) {a b : P} (hab : a ≠ b) {L : Set P} (hL : L ∈ ℒ)
    (ha : a ∈ L) (hb : b ∈ L) : pj ℒ a b = L := by
  ext x
  simp only [pj, mem_insert_iff, mem_ofPred_eq]
  constructor
  · rintro (rfl | ⟨-, L', hL', ha', hb', hx⟩)
    · exact ha
    · rwa [(hP.1 a b hab).unique ⟨hL', ha', hb'⟩ ⟨hL, ha, hb⟩] at hx
  · intro hx; exact Or.inr ⟨hab, L, hL, ha, hb, hx⟩

theorem exists_line (hP : IsProjectiveSpace ℒ) {a b : P} (hab : a ≠ b) :
    ∃ L ∈ ℒ, a ∈ L ∧ b ∈ L := by
  obtain ⟨L, ⟨hL, ha, hb⟩, -⟩ := hP.1 a b hab
  exact ⟨L, hL, ha, hb⟩

theorem pj_mem (hP : IsProjectiveSpace ℒ) {a b : P} (hab : a ≠ b) : pj ℒ a b ∈ ℒ := by
  obtain ⟨L, hL, ha, hb⟩ := exists_line hP hab
  rwa [pj_eq_line hP hab hL ha hb]

theorem mem_pj_right (hP : IsProjectiveSpace ℒ) {a b : P} : b ∈ pj ℒ a b := by
  by_cases hab : a = b
  · subst hab; exact mem_pj_left
  · obtain ⟨L, hL, ha, hb⟩ := exists_line hP hab
    rw [pj_eq_line hP hab hL ha hb]; exact hb

theorem pj_comm (hP : IsProjectiveSpace ℒ) (a b : P) : pj ℒ a b = pj ℒ b a := by
  by_cases hab : a = b
  · subst hab; rfl
  · obtain ⟨L, hL, ha, hb⟩ := exists_line hP hab
    rw [pj_eq_line hP hab hL ha hb, pj_eq_line hP (Ne.symm hab) hL hb ha]

theorem isFlat_pj (hP : IsProjectiveSpace ℒ) (a b : P) : IsFlat ℒ (pj ℒ a b) := by
  by_cases hab : a = b
  · subst hab; rw [pj_self]; exact isFlat_singleton a
  · exact isFlat_of_mem hP (pj_mem hP hab)

/-- A flat containing two points contains the flat they span. -/
theorem pj_subset {S : Set P} (hS : IsFlat ℒ S) {a b : P} (ha : a ∈ S) (hb : b ∈ S) :
    pj ℒ a b ⊆ S := by
  rintro x (rfl | ⟨hab, L, hL, haL, hbL, hx⟩)
  · exact ha
  · exact hS a ha b hb hab L hL haL hbL hx

/-- Two distinct points of a line span that line. -/
theorem pj_eq_of_mem (hP : IsProjectiveSpace ℒ) {a b x : P} (hx : x ∈ pj ℒ a b) (hxa : x ≠ a) :
    pj ℒ a x = pj ℒ a b := by
  have hab : a ≠ b := by
    rintro rfl; rw [pj_self] at hx; exact hxa hx
  exact pj_eq_line hP (Ne.symm hxa) (pj_mem hP hab) mem_pj_left hx

/-- Pasch's form of Veblen's axiom: if `x` lies on the span of `u` and `y`, and `y` on the span of
`v` and `w`, then some point `t` of the span of `u` and `v` has `x` on the span of `t` and `w`. -/
theorem pasch (hP : IsProjectiveSpace ℒ) {u y v w x : P} (hx : x ∈ pj ℒ u y)
    (hy : y ∈ pj ℒ v w) : ∃ t ∈ pj ℒ u v, x ∈ pj ℒ t w := by
  by_cases hxw : x = w
  · exact ⟨u, mem_pj_left, hxw ▸ mem_pj_right hP⟩
  by_cases hxu : x = u
  · exact ⟨u, mem_pj_left, hxu ▸ mem_pj_left⟩
  by_cases huy : u = y
  · subst huy; rw [pj_self] at hx; exact absurd hx hxu
  by_cases hxy : x = y
  · exact ⟨v, mem_pj_right hP, hxy ▸ hy⟩
  by_cases hvw : v = w
  · subst hvw; rw [pj_self] at hy; rw [mem_singleton_iff.1 hy] at hx
    exact ⟨x, hx, mem_pj_left⟩
  by_cases hyv : y = v
  · subst hyv; exact ⟨x, hx, mem_pj_left⟩
  by_cases hyw : y = w
  · subst hyw; exact ⟨u, mem_pj_left, hx⟩
  by_cases huM : u ∈ pj ℒ v w
  · refine ⟨v, mem_pj_right hP, ?_⟩
    exact pj_subset (isFlat_pj hP v w) huM hy hx
  -- the generic case
  have huv : u ≠ v := fun h => huM (h ▸ mem_pj_left)
  have huw : u ≠ w := fun h => huM (h ▸ mem_pj_right hP)
  have hxM : x ∉ pj ℒ v w := by
    intro hxM
    have h1 : pj ℒ u x = pj ℒ u y := pj_eq_of_mem hP hx hxu
    have h2 : pj ℒ x y = pj ℒ u y := by
      rw [pj_comm hP x y]
      have hx' : x ∈ pj ℒ y u := by rwa [pj_comm hP]
      rw [pj_eq_of_mem hP hx' hxy, pj_comm hP]
    apply huM
    have : pj ℒ u y ⊆ pj ℒ v w := by
      rw [← h2]; exact pj_subset (isFlat_pj hP v w) hxM hy
    exact this mem_pj_left
  have hxv : x ≠ v := fun h => hxM (h ▸ mem_pj_left)
  obtain ⟨t, ht3, ht4⟩ := hP.2.2 x u w v hxu hxw hxv huw huv (Ne.symm hvw)
    (pj ℒ u y) (pj_mem hP huy) (pj ℒ v w) (pj_mem hP hvw) hx mem_pj_left (mem_pj_right hP)
    mem_pj_left ⟨y, mem_pj_right hP, hy⟩
    (pj ℒ x w) (pj_mem hP hxw) (pj ℒ u v) (pj_mem hP huv) mem_pj_left (mem_pj_right hP)
    mem_pj_left (mem_pj_right hP)
  refine ⟨t, ht4, ?_⟩
  have htw : t ≠ w := by
    intro h
    rw [h] at ht4
    apply huM
    rw [pj_eq_line hP hvw (pj_mem hP huv) (mem_pj_right hP) ht4]
    exact mem_pj_left
  have hxt : x ∈ pj ℒ x w := mem_pj_left
  rw [pj_comm hP t w]
  have ht' : t ∈ pj ℒ w x := by rwa [pj_comm hP]
  rw [pj_eq_of_mem hP ht' htw, pj_comm hP]; exact hxt

/-! ### The complete lattice of flats -/

instance : InfSet (Flat ℒ) :=
  ⟨fun s => ⟨⋂₀ (Subtype.val '' s), isFlat_sInter (by rintro _ ⟨F, -, rfl⟩; exact F.2)⟩⟩

theorem coe_sInf (s : Set (Flat ℒ)) : ((sInf s : Flat ℒ) : Set P) = ⋂₀ (Subtype.val '' s) := rfl

theorem isGLB_sInf (s : Set (Flat ℒ)) : IsGLB s (sInf s) := by
  refine ⟨fun F hF => ?_, fun G hG => ?_⟩
  · exact sInter_subset_of_mem ⟨F, hF, rfl⟩
  · show (G : Set P) ⊆ ⋂₀ (Subtype.val '' s)
    rintro x hx _ ⟨F, hF, rfl⟩
    exact hG hF hx

/-- The flats of `ℒ` form a complete lattice; meets are intersections. -/
instance instCompleteLatticeFlat : CompleteLattice (Flat ℒ) := completeLatticeOfInf _ isGLB_sInf

theorem le_iff_subset {A B : Flat ℒ} : A ≤ B ↔ (A : Set P) ⊆ B := Iff.rfl

@[simp] theorem coe_inf (A B : Flat ℒ) : ((A ⊓ B : Flat ℒ) : Set P) = (A : Set P) ∩ B := by
  apply Subset.antisymm
  · exact subset_inter (inf_le_left : A ⊓ B ≤ A) (inf_le_right : A ⊓ B ≤ B)
  · have hflat : IsFlat ℒ ((A : Set P) ∩ B) := by
      have := isFlat_sInter (ℒ := ℒ) (S := {(A : Set P), (B : Set P)})
        (by rintro T (rfl | rfl); exacts [A.2, B.2])
      simpa using this
    have h1 : (⟨_, hflat⟩ : Flat ℒ) ≤ A := inter_subset_left
    have h2 : (⟨_, hflat⟩ : Flat ℒ) ≤ B := inter_subset_right
    exact le_inf h1 h2

@[simp] theorem coe_bot : ((⊥ : Flat ℒ) : Set P) = ∅ :=
  eq_empty_of_subset_empty (bot_le (a := (⟨∅, isFlat_empty⟩ : Flat ℒ)))

@[simp] theorem coe_top : ((⊤ : Flat ℒ) : Set P) = univ :=
  eq_univ_of_univ_subset (le_top (a := (⟨univ, isFlat_univ⟩ : Flat ℒ)))

theorem eq_bot_iff_coe {A : Flat ℒ} : A = ⊥ ↔ (A : Set P) = ∅ := by
  rw [← coe_bot, Subtype.ext_iff]

theorem ne_bot_iff_nonempty {A : Flat ℒ} : A ≠ ⊥ ↔ (A : Set P).Nonempty := by
  rw [Ne, eq_bot_iff_coe, ← not_nonempty_iff_eq_empty, not_not]

/-- The singleton flat `{p}`. -/
def pt (ℒ : Set (Set P)) (p : P) : Flat ℒ := ⟨{p}, isFlat_singleton p⟩

@[simp] theorem coe_pt (p : P) : ((pt ℒ p : Flat ℒ) : Set P) = {p} := rfl

theorem pt_le_iff {p : P} {A : Flat ℒ} : pt ℒ p ≤ A ↔ p ∈ (A : Set P) := singleton_subset_iff

theorem pt_injective : Function.Injective (pt ℒ) := by
  intro p q h
  have := congrArg Subtype.val h
  simpa using this

/-- The atoms of the lattice of flats are exactly the singletons. -/
theorem isAtom_iff {A : Flat ℒ} : IsAtom A ↔ ∃ p, A = pt ℒ p := by
  constructor
  · intro hA
    obtain ⟨p, hp⟩ := ne_bot_iff_nonempty.1 hA.1
    refine ⟨p, ?_⟩
    have hle : pt ℒ p ≤ A := pt_le_iff.2 hp
    have hne : pt ℒ p ≠ ⊥ := ne_bot_iff_nonempty.2 ⟨p, rfl⟩
    exact ((hA.le_iff.1 hle).resolve_left hne).symm
  · rintro ⟨p, rfl⟩
    refine ⟨ne_bot_iff_nonempty.2 ⟨p, rfl⟩, fun B hB => ?_⟩
    rw [eq_bot_iff_coe]
    have hsub : (B : Set P) ⊆ {p} := hB.le
    rcases subset_singleton_iff_eq.1 hsub with h | h
    · exact h
    · exact absurd hB (by rw [show B = pt ℒ p from Subtype.ext h]; exact lt_irrefl _)

theorem isAtom_pt (p : P) : IsAtom (pt ℒ p) := isAtom_iff.2 ⟨p, rfl⟩

/-- Every flat is the join of the singletons it contains. -/
theorem sSup_pts (A : Flat ℒ) : sSup {B | ∃ p ∈ (A : Set P), B = pt ℒ p} = A := by
  apply le_antisymm
  · exact sSup_le (by rintro _ ⟨p, hp, rfl⟩; exact pt_le_iff.2 hp)
  · intro p hp
    have : pt ℒ p ≤ sSup {B : Flat ℒ | ∃ q ∈ (A : Set P), B = pt ℒ q} := le_sSup ⟨p, hp, rfl⟩
    exact this (mem_singleton p)

instance instIsAtomisticFlat : IsAtomistic (Flat ℒ) := by
  refine ⟨fun A => ⟨{B : Flat ℒ | ∃ p ∈ (A : Set P), B = pt ℒ p}, ?_, ?_⟩⟩
  · have h := isLUB_sSup {B : Flat ℒ | ∃ p ∈ (A : Set P), B = pt ℒ p}
    rwa [sSup_pts A] at h
  · rintro _ ⟨p, -, rfl⟩; exact isAtom_pt p

/-! ### Joins -/

/-- The union of the joining lines of points of `A` and `B`. -/
def joinSet (ℒ : Set (Set P)) (A B : Set P) : Set P := {x | ∃ a ∈ A, ∃ b ∈ B, x ∈ pj ℒ a b}

theorem isFlat_joinSet (hP : IsProjectiveSpace ℒ) {A B : Set P} (hA : IsFlat ℒ A)
    (hB : IsFlat ℒ B) : IsFlat ℒ (joinSet ℒ A B) := by
  rintro p ⟨a₁, ha₁, b₁, hb₁, hp⟩ q ⟨a₂, ha₂, b₂, hb₂, hq⟩ hpq L hL hpL hqL z hz
  rw [← pj_eq_line hP hpq hL hpL hqL, pj_comm hP] at hz
  obtain ⟨t, ht, hzt⟩ := pasch hP hz hp
  rw [pj_comm hP] at ht
  obtain ⟨s, hs, hts⟩ := pasch hP ht hq
  rw [pj_comm hP] at hzt hts
  obtain ⟨r, hr, hzr⟩ := pasch hP hzt hts
  exact ⟨s, pj_subset hA ha₁ ha₂ hs, r, pj_subset hB hb₁ hb₂ hr, by rwa [pj_comm hP]⟩

theorem joinSet_subset {A B S : Set P} (hS : IsFlat ℒ S) (hA : A ⊆ S) (hB : B ⊆ S) :
    joinSet ℒ A B ⊆ S := by
  rintro x ⟨a, ha, b, hb, hx⟩; exact pj_subset hS (hA ha) (hB hb) hx

/-- The join of two nonempty flats is the union of the lines joining their points. -/
theorem coe_sup_of_nonempty (hP : IsProjectiveSpace ℒ) {A B : Flat ℒ}
    (hA : (A : Set P).Nonempty) (hB : (B : Set P).Nonempty) :
    ((A ⊔ B : Flat ℒ) : Set P) = joinSet ℒ A B := by
  let J : Flat ℒ := ⟨joinSet ℒ A B, isFlat_joinSet hP A.2 B.2⟩
  have hAJ : A ≤ J := by
    intro a ha; obtain ⟨b, hb⟩ := hB; exact ⟨a, ha, b, hb, mem_pj_left⟩
  have hBJ : B ≤ J := by
    intro b hb; obtain ⟨a, ha⟩ := hA; exact ⟨a, ha, b, hb, mem_pj_right hP⟩
  apply Subset.antisymm
  · exact (sup_le hAJ hBJ : A ⊔ B ≤ J)
  · exact joinSet_subset (A ⊔ B).2 (le_sup_left : A ≤ A ⊔ B) (le_sup_right : B ≤ A ⊔ B)

theorem mem_sup_iff (hP : IsProjectiveSpace ℒ) {A B : Flat ℒ} {x : P} :
    x ∈ ((A ⊔ B : Flat ℒ) : Set P) ↔
      x ∈ (A : Set P) ∨ x ∈ (B : Set P) ∨ ∃ a ∈ (A : Set P), ∃ b ∈ (B : Set P), x ∈ pj ℒ a b := by
  rcases (A : Set P).eq_empty_or_nonempty with hA | hA
  · have : A = ⊥ := eq_bot_iff_coe.2 hA
    subst this; simp
  rcases (B : Set P).eq_empty_or_nonempty with hB | hB
  · have : B = ⊥ := eq_bot_iff_coe.2 hB
    subst this; simp
  rw [coe_sup_of_nonempty hP hA hB]
  constructor
  · intro h; exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · obtain ⟨b, hb⟩ := hB; exact ⟨x, h, b, hb, mem_pj_left⟩
    · obtain ⟨a, ha⟩ := hA; exact ⟨a, ha, x, h, mem_pj_right hP⟩
    · exact h

/-- The join of two distinct points is the line through them. -/
theorem coe_pt_sup_pt (hP : IsProjectiveSpace ℒ) (a b : P) :
    ((pt ℒ a ⊔ pt ℒ b : Flat ℒ) : Set P) = pj ℒ a b := by
  rw [coe_sup_of_nonempty hP ⟨a, rfl⟩ ⟨b, rfl⟩]
  ext x; simp [joinSet]

theorem pt_sup_pt_eq_line (hP : IsProjectiveSpace ℒ) {a b : P} (hab : a ≠ b) {L : Set P}
    (hL : L ∈ ℒ) (ha : a ∈ L) (hb : b ∈ L) :
    ((pt ℒ a ⊔ pt ℒ b : Flat ℒ) : Set P) = L := by
  rw [coe_pt_sup_pt hP, pj_eq_line hP hab hL ha hb]

/-- The lattice of flats of a projective space is modular. -/
theorem isModularLattice (hP : IsProjectiveSpace ℒ) : IsModularLattice (Flat ℒ) := by
  refine ⟨fun {x y z} hxz => ?_⟩
  intro p hp
  rw [coe_inf] at hp
  obtain ⟨hpxy, hpz⟩ := hp
  rw [mem_sup_iff hP] at hpxy ⊢
  rcases hpxy with h | h | ⟨a, ha, b, hb, hpab⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (by rw [coe_inf]; exact ⟨h, hpz⟩))
  · by_cases hpa : p = a
    · exact Or.inl (hpa ▸ ha)
    · have hb' : b ∈ pj ℒ a p := by rw [pj_eq_of_mem hP hpab hpa]; exact mem_pj_right hP
      have hbz : b ∈ (z : Set P) := pj_subset z.2 (hxz ha) hpz hb'
      exact Or.inr (Or.inr ⟨a, ha, b, by rw [coe_inf]; exact ⟨hb, hbz⟩, hpab⟩)

/-- Every line is a flat, as an element of the lattice of flats. -/
def lineFlat (hP : IsProjectiveSpace ℒ) {L : Set P} (hL : L ∈ ℒ) : Flat ℒ := ⟨L, isFlat_of_mem hP hL⟩

end ProjectiveFaces.Incidence
