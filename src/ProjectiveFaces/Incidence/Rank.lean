module

public import Mathlib.Order.ModularLattice
public import Mathlib.Order.KrullDimension
public import Mathlib.Order.CompactlyGenerated.Basic

/-!
# Rank in modular lattices of finite height

For a modular lattice `L` with a least element, `rank x` is the height of `x` (the largest number
of strict steps in a chain below `x`), as a natural number. Where heights are finite:

* covering raises the rank by one (`rank_covBy`), so the lattice is graded (the Jordan–Dedekind
  chain condition);
* the modular rank formula `rank (a ⊔ b) + rank (a ⊓ b) = rank a + rank b` (`rankFormula`);
* atoms have rank one and the bottom rank zero.

For a complete atomistic modular lattice of finite height:

* a finite set of atoms is independent (`sSupIndep`) iff the rank of its join is its size;
* every independent set of atoms below `x` extends to an independent set of `rank x` atoms with
  join `x` (basis extension); in particular `rank ⊤` independent atoms have join `⊤`
  (`basisJoin`) and two distinct atoms extend to such a frame (`exists_frame`);
* joins of subfamilies of an independent family of atoms form a Boolean lattice
  (`frame_sSup_inter`, `frame_sSup_le_iff`);
* the lattice satisfies the ascending chain condition and is complemented.

These facts are classical: G. Birkhoff, *Lattice Theory*, 3rd ed., AMS 1967, Chapter II §8
(Theorem 16, the rank formula in modular lattices of finite length) and Chapter IV §4
(independence and bases in geometric lattices).
-/

@[expose] public section

namespace ProjectiveFaces.Incidence

open Order

variable {L : Type*}

section Basic

variable [Lattice L] [OrderBot L]

/-- The rank of `x`: its height, as a natural number (meaningful when the height is finite). -/
noncomputable def rank (x : L) : ℕ := (Order.height x).toNat

omit [OrderBot L] in
theorem coe_rank {x : L} (hx : height x ≠ ⊤) : (rank x : ℕ∞) = height x := ENat.natCast_toNat hx

omit [OrderBot L] in
theorem height_ne_top_of_le {x y : L} (h : x ≤ y) (hy : height y ≠ ⊤) : height x ≠ ⊤ :=
  ne_top_of_le_ne_top hy (height_mono h)

omit [OrderBot L] in
theorem rank_lt_rank {x y : L} (h : x < y) (hy : height y ≠ ⊤) : rank x < rank y := by
  have hx := height_ne_top_of_le h.le hy
  have := height_strictMono h (lt_top_iff_ne_top.2 hx)
  rw [← coe_rank hx, ← coe_rank hy] at this
  exact_mod_cast this

omit [OrderBot L] in
theorem rank_le_rank {x y : L} (h : x ≤ y) (hy : height y ≠ ⊤) : rank x ≤ rank y := by
  rcases h.lt_or_eq with h | rfl
  · exact (rank_lt_rank h hy).le
  · rfl

omit [OrderBot L] in
theorem eq_of_le_of_rank_eq {x y : L} (h : x ≤ y) (hy : height y ≠ ⊤) (hr : rank x = rank y) :
    x = y := by
  by_contra hne
  exact (rank_lt_rank (lt_of_le_of_ne h hne) hy).ne hr

@[simp] theorem rank_bot : rank (⊥ : L) = 0 := by simp [rank]

theorem rank_eq_zero_iff {x : L} (hx : height x ≠ ⊤) : rank x = 0 ↔ x = ⊥ := by
  constructor
  · intro h
    by_contra hne
    have := rank_lt_rank (bot_lt_iff_ne_bot.2 hne) hx
    simp_all
  · rintro rfl; exact rank_bot

/-- An atom has height one. -/
theorem height_of_isAtom {a : L} (ha : IsAtom a) : height a = 1 := by
  rw [height_eq_iSup_lt_height]
  apply le_antisymm
  · exact iSup₂_le fun y hy => by rw [ha.lt_iff.1 hy]; simp
  · exact le_iSup₂_of_le (⊥ : L) ha.bot_lt (by simp)

theorem rank_of_isAtom {a : L} (ha : IsAtom a) : rank a = 1 := by
  simp [rank, height_of_isAtom ha]

omit [OrderBot L] in
theorem covBy_of_rank {x y : L} (h : x < y) (hy : height y ≠ ⊤) (hr : rank y = rank x + 1) :
    x ⋖ y := by
  refine ⟨h, fun z hxz hzy => ?_⟩
  have h1 := rank_lt_rank hxz (height_ne_top_of_le hzy.le hy)
  have h2 := rank_lt_rank hzy hy
  omega

omit [OrderBot L] in
theorem exists_covBy_rank {y : L} (hy : height y ≠ ⊤) (h : 0 < rank y) :
    ∃ c, c ⋖ y ∧ rank y = rank c + 1 := by
  have hlt : ((rank y - 1 : ℕ) : ℕ∞) < height y := by
    rw [← coe_rank hy]; exact_mod_cast (by omega)
  obtain ⟨c, hcy, hc⟩ := (coe_lt_height_iff (lt_top_iff_ne_top.2 hy)).1 hlt
  have hcr : rank c = rank y - 1 := by rw [rank, hc, ENat.toNat_natCast]
  exact ⟨c, covBy_of_rank hcy hy (by omega), by omega⟩

omit [OrderBot L] in
/-- Below `y`, every `x < y` lies below some element covered by `y`. -/
theorem exists_le_covBy {x y : L} (hxy : x < y) (hy : height y ≠ ⊤) :
    ∃ z, x ≤ z ∧ z ⋖ y := by
  suffices ∀ n : ℕ, ∀ x : L, x < y → rank y - rank x = n → ∃ z, x ≤ z ∧ z ⋖ y from
    this _ x hxy rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hxy hn
    by_cases hc : x ⋖ y
    · exact ⟨x, le_rfl, hc⟩
    · obtain ⟨w, hxw, hwy⟩ := (not_covBy_iff hxy).1 hc
      have h1 := rank_lt_rank hxw (height_ne_top_of_le hwy.le hy)
      have h2 := rank_lt_rank hwy hy
      obtain ⟨z, hwz, hz⟩ := ih (rank y - rank w) (by omega) w hwy rfl
      exact ⟨z, hxw.le.trans hwz, hz⟩

end Basic

section Modular

variable [Lattice L] [OrderBot L] [IsModularLattice L]

/-- In a modular lattice, covering raises the rank by exactly one (where heights are finite). -/
theorem rank_covBy {a b : L} (hab : a ⋖ b) (hb : height b ≠ ⊤) : rank b = rank a + 1 := by
  suffices ∀ n : ℕ, ∀ a b : L, rank b = n → a ⋖ b → height b ≠ ⊤ → rank b = rank a + 1 from
    this _ a b rfl hab hb
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hn hab hb
    have hlt := rank_lt_rank hab.lt hb
    obtain ⟨c, hcb, hc⟩ := exists_covBy_rank hb (by omega)
    by_cases hca : c = a
    · subst hca; exact hc
    have hca' : ¬ c ≤ a := fun hle => by
      rcases hle.lt_or_eq with hlt' | heq
      · exact hcb.2 hlt' hab.lt
      · exact hca heq
    have hsup : a ⊔ c = b := by
      have h1 : a < a ⊔ c := lt_of_le_of_ne le_sup_left (fun h => hca' (h ▸ le_sup_right))
      have h2 : a ⊔ c ≤ b := sup_le hab.le hcb.le
      by_contra hne
      exact hab.2 h1 (lt_of_le_of_ne h2 hne)
    have hcov : a ⊓ c ⋖ c := IsLowerModularLattice.inf_covBy_of_covBy_sup (hsup ▸ hab)
    have hcfin := height_ne_top_of_le hcb.le hb
    have h1 := ih (rank c) (by have := rank_lt_rank hcb.lt hb; omega) (a ⊓ c) c rfl hcov hcfin
    have hac : a ⊓ c < a := by
      refine lt_of_le_of_ne inf_le_left (fun h => ?_)
      have hac : a ≤ c := h ▸ inf_le_right
      rcases hac.lt_or_eq with hlt' | heq
      · exact hab.2 hlt' hcb.lt
      · exact hca heq.symm
    have h2 := rank_lt_rank hac (height_ne_top_of_le hab.le hb)
    omega

theorem height_covBy {a b : L} (hab : a ⋖ b) (hb : height b ≠ ⊤) :
    height b = height a + 1 := by
  rw [← coe_rank hb, ← coe_rank (height_ne_top_of_le hab.le hb), rank_covBy hab hb]
  push_cast; rfl

/-- **Rank formula** for modular lattices: `rank (a ⊔ b) + rank (a ⊓ b) = rank a + rank b`
whenever `a ⊔ b` has finite height (Birkhoff, *Lattice Theory*, Chapter II, Theorem 16). -/
theorem rankFormula (a b : L) (h : height (a ⊔ b) ≠ ⊤) :
    rank (a ⊔ b) + rank (a ⊓ b) = rank a + rank b := by
  suffices ∀ n : ℕ, ∀ a : L, height (a ⊔ b) ≠ ⊤ → rank a - rank (a ⊓ b) = n →
      rank (a ⊔ b) + rank (a ⊓ b) = rank a + rank b from this _ a h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a h hn
    have hafin := height_ne_top_of_le (le_sup_left : a ≤ a ⊔ b) h
    by_cases hle : a ≤ b
    · rw [sup_eq_right.2 hle, inf_eq_left.2 hle]; omega
    have hlt : a ⊓ b < a := lt_of_le_of_ne inf_le_left (fun h' => hle (h' ▸ inf_le_right))
    obtain ⟨a', ha'1, ha'⟩ := exists_le_covBy hlt hafin
    have hinf : a' ⊓ b = a ⊓ b :=
      le_antisymm (inf_le_inf_right b ha'.le) (le_inf ha'1 inf_le_right)
    have hmeet : a ⊓ (a' ⊔ b) = a' := by
      rw [inf_comm, sup_inf_assoc_of_le b ha'.le, inf_comm b a]
      exact sup_eq_left.2 ha'1
    have hcov0 : a ⊓ (a' ⊔ b) ⋖ a := by rw [hmeet]; exact ha'
    have hcov : a' ⊔ b ⋖ a ⊔ (a' ⊔ b) := covBy_sup_of_inf_covBy_left hcov0
    have hsup : a ⊔ (a' ⊔ b) = a ⊔ b := by
      rw [← sup_assoc, sup_eq_left.2 ha'.le]
    rw [hsup] at hcov
    have r1 := rank_covBy hcov h
    have r2 := rank_covBy ha' hafin
    have hfin' := height_ne_top_of_le hcov.le h
    have hlt' := rank_lt_rank hlt hafin
    have := ih (rank a' - rank (a' ⊓ b)) (by rw [hinf]; omega) a' hfin' rfl
    rw [hinf] at this
    omega

/-- Adjoining an atom not below `x` raises the rank by one. -/
theorem rank_sup_atom {x p : L} (hp : IsAtom p) (hpx : ¬ p ≤ x) (h : height (x ⊔ p) ≠ ⊤) :
    rank (x ⊔ p) = rank x + 1 := by
  have hinf : x ⊓ p = ⊥ := (hp.le_iff.1 inf_le_right).resolve_right (fun h' => hpx (h' ▸ inf_le_left))
  have := rankFormula x p h
  rw [hinf, rank_bot, rank_of_isAtom hp] at this
  omega

theorem rank_sup_atom_le {x p : L} (hp : IsAtom p) (h : height (x ⊔ p) ≠ ⊤) :
    rank (x ⊔ p) ≤ rank x + 1 := by
  have := rankFormula x p h
  rw [rank_of_isAtom hp] at this
  omega

/-- The join of two distinct atoms has rank two. -/
theorem rank_atom_sup_atom {p q : L} (hp : IsAtom p) (hq : IsAtom q) (hpq : p ≠ q)
    (h : height (p ⊔ q) ≠ ⊤) : rank (p ⊔ q) = 2 := by
  have hqp : ¬ q ≤ p := fun hle => hpq ((hp.le_iff.1 hle).resolve_left hq.1).symm
  rw [rank_sup_atom hq hqp h, rank_of_isAtom hp]

end Modular

section Complete

variable [CompleteLattice L] [IsModularLattice L]

omit [IsModularLattice L] in
theorem height_ne_top' (hfin : height (⊤ : L) ≠ ⊤) (x : L) : height x ≠ ⊤ :=
  height_ne_top_of_le le_top hfin

omit [IsModularLattice L] in
/-- Finite height implies the ascending chain condition. -/
theorem wellFoundedGT_of_height (hfin : height (⊤ : L) ≠ ⊤) : WellFoundedGT L := by
  have key : ∀ x y : L, y < x → rank (⊤ : L) - rank x < rank (⊤ : L) - rank y := by
    intro x y hxy
    have h1 := rank_lt_rank hxy (height_ne_top' hfin x)
    have h2 := rank_le_rank (le_top : x ≤ ⊤) hfin
    omega
  exact Subrelation.wf (r := InvImage (· < ·) fun x : L => rank (⊤ : L) - rank x)
    (fun hxy => key _ _ hxy) (InvImage.wf _ wellFounded_lt)

/-- An atomistic modular lattice of finite height is complemented. -/
theorem complementedLattice_of_height [IsAtomistic L] (hfin : height (⊤ : L) ≠ ⊤) :
    ComplementedLattice L := by
  have := wellFoundedGT_of_height hfin
  have := IsCompactlyGenerated.of_wellFoundedGT (α := L)
  exact complementedLattice_of_isAtomistic

omit [IsModularLattice L] in
theorem sSup_coe_insert [DecidableEq L] (a : L) (T : Finset L) :
    sSup (↑(insert a T) : Set L) = a ⊔ sSup (↑T : Set L) := by
  rw [Finset.coe_insert, sSup_insert]

theorem rank_sSup_le_card (hfin : height (⊤ : L) ≠ ⊤) (T : Finset L)
    (hT : ∀ a ∈ T, IsAtom a) : rank (sSup (↑T : Set L)) ≤ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T haT ih =>
    rw [sSup_coe_insert, Finset.card_insert_of_notMem haT, sup_comm]
    have := rank_sup_atom_le (x := sSup (↑T : Set L)) (hT a (Finset.mem_insert_self a T))
      (height_ne_top' hfin _)
    have := ih (fun b hb => hT b (Finset.mem_insert_of_mem hb))
    omega

/-- The join of an independent finite set of atoms has rank equal to its size. -/
theorem rank_sSup_of_sSupIndep (hfin : height (⊤ : L) ≠ ⊤) (T : Finset L)
    (hT : ∀ a ∈ T, IsAtom a) (hi : sSupIndep (↑T : Set L)) : rank (sSup (↑T : Set L)) = T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T haT ih =>
    rw [sSup_coe_insert, Finset.card_insert_of_notMem haT, sup_comm]
    have hiT : sSupIndep (↑T : Set L) := hi.mono (by simp)
    have hdis : Disjoint a (sSup (↑T : Set L)) := by
      have := hi (Finset.mem_coe.2 (Finset.mem_insert_self a T))
      rwa [Finset.coe_insert, Set.insert_sdiff_self_of_notMem (Finset.mem_coe.not.2 haT)] at this
    have ha := hT a (Finset.mem_insert_self a T)
    have hle : ¬ a ≤ sSup (↑T : Set L) := fun h => ha.1 (hdis.eq_bot_of_le h)
    rw [rank_sup_atom ha hle (height_ne_top' hfin _),
      ih (fun b hb => hT b (Finset.mem_insert_of_mem hb)) hiT]

/-- A finite set of atoms whose join has rank equal to its size is independent. -/
theorem sSupIndep_of_rank (hfin : height (⊤ : L) ≠ ⊤) (T : Finset L)
    (hT : ∀ a ∈ T, IsAtom a) (h : rank (sSup (↑T : Set L)) = T.card) :
    sSupIndep (↑T : Set L) := by
  classical
  intro a haT
  have ha := hT a haT
  rw [disjoint_iff]
  -- otherwise `a` lies below the join of the others and the rank drops
  by_contra hne
  have hle : a ≤ sSup ((↑T : Set L) \ {a}) := by
    have h' := (ha.le_iff.1 (inf_le_left : a ⊓ sSup ((↑T : Set L) \ {a}) ≤ a)).resolve_left hne
    calc a = a ⊓ sSup ((↑T : Set L) \ {a}) := h'.symm
      _ ≤ _ := inf_le_right
  have hsub : ((↑T : Set L) \ {a}) = ↑(T.erase a) := by simp
  rw [hsub] at hle
  have heq : sSup (↑T : Set L) = sSup (↑(T.erase a) : Set L) := by
    apply le_antisymm
    · calc sSup (↑T : Set L) = sSup (insert a (↑(T.erase a) : Set L)) := by
            rw [← Finset.coe_insert, Finset.insert_erase haT]
        _ = a ⊔ sSup (↑(T.erase a) : Set L) := sSup_insert
        _ ≤ _ := sup_le hle le_rfl
    · exact sSup_le_sSup (by simp)
  have h1 := rank_sSup_le_card hfin (T.erase a) (fun b hb => hT b (Finset.mem_of_mem_erase hb))
  have h2 := Finset.card_erase_of_mem haT
  have h3 : 0 < T.card := Finset.card_pos.2 ⟨a, haT⟩
  rw [heq] at h
  omega

/-- A finite set of atoms is independent iff the rank of its join is its size. -/
theorem sSupIndep_iff_rank (hfin : height (⊤ : L) ≠ ⊤) (T : Finset L)
    (hT : ∀ a ∈ T, IsAtom a) :
    sSupIndep (↑T : Set L) ↔ rank (sSup (↑T : Set L)) = T.card :=
  ⟨rank_sSup_of_sSupIndep hfin T hT, sSupIndep_of_rank hfin T hT⟩

variable [IsAtomistic L]

omit [IsModularLattice L] in
theorem exists_atom_le_not_le {x y : L} (h : x < y) : ∃ p, IsAtom p ∧ p ≤ y ∧ ¬ p ≤ x := by
  by_contra hne'
  have hne : ∀ p, IsAtom p → p ≤ y → p ≤ x := fun p hp hpy => by
    by_contra h'; exact hne' ⟨p, hp, hpy, h'⟩
  obtain ⟨s, hs, hsa⟩ := eq_sSup_atoms y
  have : y ≤ x := by
    rw [hs]; exact sSup_le fun a ha => hne a (hsa a ha) (hs ▸ le_sSup ha)
  exact h.not_ge this

/-- **Basis extension**: an independent finite set of atoms with join below `x` extends to an
independent set of `rank x` atoms with join `x`. -/
theorem exists_basis_extension (hfin : height (⊤ : L) ≠ ⊤) {T : Finset L}
    (hT : ∀ a ∈ T, IsAtom a) (hi : sSupIndep (↑T : Set L)) {x : L}
    (hTx : sSup (↑T : Set L) ≤ x) :
    ∃ T' : Finset L, T ⊆ T' ∧ (∀ a ∈ T', IsAtom a) ∧ sSupIndep (↑T' : Set L) ∧
      sSup (↑T' : Set L) = x ∧ T'.card = rank x := by
  classical
  suffices ∀ n : ℕ, ∀ T : Finset L, (∀ a ∈ T, IsAtom a) → sSupIndep (↑T : Set L) →
      sSup (↑T : Set L) ≤ x → rank x - T.card = n →
      ∃ T' : Finset L, T ⊆ T' ∧ (∀ a ∈ T', IsAtom a) ∧ sSupIndep (↑T' : Set L) ∧
        sSup (↑T' : Set L) = x ∧ T'.card = rank x from this _ T hT hi hTx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hT hi hTx hn
    have hr := rank_sSup_of_sSupIndep hfin T hT hi
    rcases hTx.lt_or_eq with hlt | heq
    · obtain ⟨p, hp, hpx, hpT⟩ := exists_atom_le_not_le hlt
      have hpT' : p ∉ T := fun h => hpT (le_sSup (Finset.mem_coe.2 h))
      have hT1 : ∀ a ∈ insert p T, IsAtom a := by
        intro a ha
        rcases Finset.mem_insert.1 ha with rfl | ha
        · exact hp
        · exact hT a ha
      have hr1 : rank (sSup (↑(insert p T) : Set L)) = (insert p T).card := by
        rw [sSup_coe_insert, Finset.card_insert_of_notMem hpT', sup_comm,
          rank_sup_atom hp hpT (height_ne_top' hfin _), hr]
      have hi1 := sSupIndep_of_rank hfin _ hT1 hr1
      have hx1 : sSup (↑(insert p T) : Set L) ≤ x := by
        rw [sSup_coe_insert]; exact sup_le hpx hTx
      have hle := rank_le_rank hx1 (height_ne_top' hfin x)
      have hlt' := rank_lt_rank hlt (height_ne_top' hfin x)
      obtain ⟨T', hsub, h1, h2, h3, h4⟩ :=
        ih (rank x - (insert p T).card) (by rw [Finset.card_insert_of_notMem hpT']; omega)
          (insert p T) hT1 hi1 hx1 rfl
      exact ⟨T', (Finset.subset_insert p T).trans hsub, h1, h2, h3, h4⟩
    · exact ⟨T, subset_rfl, hT, hi, heq, by rw [← heq, hr]⟩

/-- Every element is the join of an independent set of `rank x` atoms. -/
theorem exists_basis (hfin : height (⊤ : L) ≠ ⊤) (x : L) :
    ∃ T : Finset L, (∀ a ∈ T, IsAtom a) ∧ sSupIndep (↑T : Set L) ∧
      sSup (↑T : Set L) = x ∧ T.card = rank x := by
  obtain ⟨T', -, h⟩ := exists_basis_extension (T := ∅) hfin (by simp) (by simp [sSupIndep_empty])
    (x := x) (by simp)
  exact ⟨T', h⟩

omit [IsAtomistic L] in
/-- **Basis join**: `rank ⊤` independent atoms have join `⊤`. -/
theorem basisJoin (hfin : height (⊤ : L) ≠ ⊤) (T : Finset L) (hT : ∀ a ∈ T, IsAtom a)
    (hi : sSupIndep (↑T : Set L)) (hcard : T.card = rank (⊤ : L)) : sSup (↑T : Set L) = ⊤ :=
  eq_of_le_of_rank_eq le_top hfin (by rw [rank_sSup_of_sSupIndep hfin T hT hi, hcard])

omit [IsAtomistic L] in
/-- **Basis join**, indexed form: an independent family of `rank ⊤` atoms has join `⊤`. -/
theorem basisJoin_fin (hfin : height (⊤ : L) ≠ ⊤) {n : ℕ} (f : Fin n → L)
    (hf : ∀ i, IsAtom (f i)) (hi : iSupIndep f) (hn : n = rank (⊤ : L)) : ⨆ i, f i = ⊤ := by
  classical
  have hinj : Function.Injective f := hi.injective (fun i => (hf i).1)
  have hT : (↑(Finset.univ.image f) : Set L) = Set.range f := by simp
  have hcard : (Finset.univ.image f).card = n := by
    rw [Finset.card_image_of_injective _ hinj]; simp
  rw [← sSup_range, ← hT]
  refine basisJoin hfin _ (by simp [hf]) ?_ (by rw [hcard, hn])
  rw [hT]; exact hi.sSupIndep_range

/-- Two distinct atoms extend to a frame: an independent set of `rank ⊤` atoms with join `⊤`. -/
theorem exists_frame (hfin : height (⊤ : L) ≠ ⊤) {p q : L} (hp : IsAtom p) (hq : IsAtom q)
    (hpq : p ≠ q) :
    ∃ T : Finset L, p ∈ T ∧ q ∈ T ∧ (∀ a ∈ T, IsAtom a) ∧ sSupIndep (↑T : Set L) ∧
      T.card = rank (⊤ : L) ∧ sSup (↑T : Set L) = ⊤ := by
  classical
  have hT0 : ∀ a ∈ ({p, q} : Finset L), IsAtom a := by simp [hp, hq]
  have hr : rank (sSup (↑({p, q} : Finset L) : Set L)) = ({p, q} : Finset L).card := by
    rw [Finset.card_pair hpq, Finset.coe_pair, sSup_pair,
      rank_atom_sup_atom hp hq hpq (height_ne_top' hfin _)]
  obtain ⟨T, hsub, h1, h2, h3, h4⟩ :=
    exists_basis_extension hfin hT0 (sSupIndep_of_rank hfin _ hT0 hr) (le_top)
  exact ⟨T, hsub (by simp), hsub (by simp), h1, h2, h4, h3⟩

omit [IsModularLattice L] [IsAtomistic L] in
/-- Subfamilies of a frame: the join of a subfamily is below the join of another iff it is a
subfamily of it. -/
theorem frame_sSup_le_iff {T : Finset L} (hT : ∀ a ∈ T, IsAtom a) (hi : sSupIndep (↑T : Set L))
    {s t : Finset L} (hs : s ⊆ T) (ht : t ⊆ T) :
    sSup (↑s : Set L) ≤ sSup (↑t : Set L) ↔ s ⊆ t := by
  refine ⟨fun h a ha => ?_, fun h => sSup_le_sSup (Finset.coe_subset.2 h)⟩
  by_contra hat
  have haT := hs ha
  have h1 : a ≤ sSup (↑t : Set L) := (le_sSup (Finset.mem_coe.2 ha)).trans h
  have h2 : sSup (↑t : Set L) ≤ sSup ((↑T : Set L) \ {a}) := by
    apply sSup_le_sSup
    intro b hb
    exact ⟨Finset.mem_coe.2 (ht hb), fun hba => hat (Set.mem_singleton_iff.1 hba ▸ hb)⟩
  exact (hT a haT).1 ((hi (Finset.mem_coe.2 haT)).eq_bot_of_le (h1.trans h2))

omit [IsAtomistic L] in
/-- Subfamilies of a frame: the meet of the joins of two subfamilies is the join of their
intersection. With `sSup_union`, the joins of subfamilies form a Boolean lattice. -/
theorem frame_sSup_inter [DecidableEq L] (hfin : height (⊤ : L) ≠ ⊤) {T : Finset L} (hT : ∀ a ∈ T, IsAtom a)
    (hi : sSupIndep (↑T : Set L)) {s t : Finset L} (hs : s ⊆ T) (ht : t ⊆ T) :
    sSup (↑(s ∩ t) : Set L) = sSup (↑s : Set L) ⊓ sSup (↑t : Set L) := by
  classical
  have hind : ∀ u ⊆ T, rank (sSup (↑u : Set L)) = u.card := fun u hu =>
    rank_sSup_of_sSupIndep hfin u (fun a ha => hT a (hu ha)) (hi.mono (Finset.coe_subset.2 hu))
  have hle : sSup (↑(s ∩ t) : Set L) ≤ sSup (↑s : Set L) ⊓ sSup (↑t : Set L) :=
    le_inf (sSup_le_sSup (by simp)) (sSup_le_sSup (by simp))
  apply eq_of_le_of_rank_eq hle (height_ne_top' hfin _)
  have hf := rankFormula (sSup (↑s : Set L)) (sSup (↑t : Set L)) (height_ne_top' hfin _)
  have hu : sSup (↑s : Set L) ⊔ sSup (↑t : Set L) = sSup (↑(s ∪ t) : Set L) := by
    rw [Finset.coe_union, sSup_union]
  rw [hu, hind _ (Finset.union_subset hs ht), hind s hs, hind t ht] at hf
  rw [hind _ (Finset.inter_subset_left.trans hs)]
  have := Finset.card_union_add_card_inter s t
  omega

end Complete

end ProjectiveFaces.Incidence
