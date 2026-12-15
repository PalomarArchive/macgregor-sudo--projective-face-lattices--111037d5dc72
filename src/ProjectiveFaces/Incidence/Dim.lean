module

public import ProjectiveFaces.Incidence.Flats
public import ProjectiveFaces.Incidence.Rank

/-!
# Dimension of a projective space and ranks of flats

* `hasProjDim_iff_height`: `HasProjDim ℒ r` says exactly that the top flat has height `r + 1` in
  the lattice of flats (heights count strict steps in chains of flats).
* Points are the flats of height one and lines the flats of height two (`height_pt`,
  `height_lineFlat`, `height_eq_one_iff`, `height_eq_two_iff`).
* `rankFormula_flats`: the rank formula for flats of a projective space of finite dimension, with
  rank zero for the empty flat, one for points, two for lines and `r + 1` for the whole space.

Reference: F. Buekenhout (ed.), *Handbook of incidence geometry*, North-Holland 1995, Chapter 2.
-/

@[expose] public section

namespace ProjectiveFaces.Incidence

open Set Order ProjectiveFacesTargets

variable {P : Type} {ℒ : Set (Set P)}

/-- `HasProjDim ℒ r` holds exactly when the top flat has height `r + 1`. -/
theorem hasProjDim_iff_height {r : ℕ} :
    HasProjDim ℒ r ↔ height (⊤ : Flat ℒ) = r + 1 := by
  constructor
  · rintro ⟨⟨c, hc, hcm⟩, hbound⟩
    apply le_antisymm
    · rw [height_le_iff]
      intro p _
      have := hbound p.length (fun i => (p i).1) (fun i => (p i).2)
        (fun i j hij => p.strictMono hij)
      exact_mod_cast this
    · let p : LTSeries (Flat ℒ) :=
        { length := r + 1
          toFun := fun i => ⟨c i, hc i⟩
          step := fun i => hcm (Fin.castSucc_lt_succ (i := i)) }
      have := length_le_height (p := p) (x := ⊤) le_top
      exact_mod_cast this
  · intro h
    refine ⟨?_, ?_⟩
    · obtain ⟨p, -, hp⟩ := exists_series_of_le_height (⊤ : Flat ℒ) (n := r + 1) (by rw [h]; rfl)
      refine ⟨fun i => (p (Fin.cast (by omega) i)).1, fun i => (p _).2, ?_⟩
      intro i j hij
      exact p.strictMono (show Fin.cast _ i < Fin.cast _ j from hij)
    · intro k c hc hcm
      let p : LTSeries (Flat ℒ) :=
        { length := k
          toFun := fun i => ⟨c i, hc i⟩
          step := fun i => hcm (Fin.castSucc_lt_succ (i := i)) }
      have := length_le_height (p := p) (x := ⊤) le_top
      rw [h] at this
      exact_mod_cast this

/-- A single point has height one. -/
theorem height_pt (p : P) : height (pt ℒ p) = 1 := height_of_isAtom (isAtom_pt p)

theorem rank_pt (p : P) : rank (pt ℒ p) = 1 := rank_of_isAtom (isAtom_pt p)

/-- An element of height one is an atom. -/
theorem isAtom_of_height_eq_one {L : Type*} [PartialOrder L] [OrderBot L] {a : L}
    (h : height a = 1) : IsAtom a := by
  refine ⟨fun hb => by simp [hb] at h, fun b hb => ?_⟩
  have hlt := height_strictMono hb
    (lt_of_le_of_lt (height_mono hb.le) (by rw [h]; exact ENat.one_lt_top))
  rw [h] at hlt
  have h2 : height b = 0 := Order.lt_one_iff.1 hlt
  exact (height_eq_zero.1 h2).eq_bot

theorem height_eq_one_iff {S : Flat ℒ} : height S = 1 ↔ ∃ p, S = pt ℒ p := by
  constructor
  · intro h; exact isAtom_iff.1 (isAtom_of_height_eq_one h)
  · rintro ⟨p, rfl⟩; exact height_pt p

/-- A flat strictly inside a line is empty or a point. -/
theorem lt_lineFlat (hP : IsProjectiveSpace ℒ) {L : Set P} (hL : L ∈ ℒ) {S : Flat ℒ}
    (hS : S < lineFlat hP hL) : S = ⊥ ∨ ∃ p, S = pt ℒ p := by
  rcases (S : Set P).eq_empty_or_nonempty with he | ⟨a, ha⟩
  · exact Or.inl (eq_bot_iff_coe.2 he)
  right
  refine ⟨a, Subtype.ext ?_⟩
  apply Subset.antisymm _ (singleton_subset_iff.2 ha)
  intro b hb
  by_contra hba
  have hLS : L ⊆ (S : Set P) := S.2 a ha b hb (Ne.symm hba) L hL (hS.le ha) (hS.le hb)
  exact hS.not_ge hLS

/-- A line has height two. -/
theorem height_lineFlat (hP : IsProjectiveSpace ℒ) {L : Set P} (hL : L ∈ ℒ) :
    height (lineFlat hP hL) = 2 := by
  obtain ⟨a, b, -, ha, hb, -, hab, -, -⟩ := hP.2.1 L hL
  rw [height_eq_iSup_lt_height]
  apply le_antisymm
  · refine iSup₂_le fun S hS => ?_
    rcases lt_lineFlat hP hL hS with rfl | ⟨p, rfl⟩
    · simp
    · rw [height_pt]; rfl
  · refine le_iSup₂_of_le (pt ℒ a) ?_ (by rw [height_pt]; rfl)
    refine lt_of_le_of_ne (pt_le_iff.2 ha) (fun h => hab ?_)
    have : b ∈ ((pt ℒ a : Flat ℒ) : Set P) := by rw [h]; exact hb
    exact (mem_singleton_iff.1 this).symm

theorem height_eq_two_iff (hP : IsProjectiveSpace ℒ) {S : Flat ℒ} :
    height S = 2 ↔ ∃ L ∈ ℒ, (S : Set P) = L := by
  constructor
  · intro h
    have hne : S ≠ ⊥ := by rintro rfl; simp at h
    obtain ⟨a, ha⟩ := ne_bot_iff_nonempty.1 hne
    have hlt : pt ℒ a < S := by
      refine lt_of_le_of_ne (pt_le_iff.2 ha) (fun he => ?_)
      have := height_pt (ℒ := ℒ) a; rw [he, h] at this; exact absurd this (by decide)
    obtain ⟨b, hbS, hba⟩ : ∃ b ∈ (S : Set P), b ∉ ((pt ℒ a : Flat ℒ) : Set P) := not_subset.1 hlt.not_ge
    have hab : a ≠ b := fun h' => hba (h' ▸ rfl)
    obtain ⟨L, hL, haL, hbL⟩ := exists_line hP hab
    refine ⟨L, hL, ?_⟩
    have hLS : lineFlat hP hL ≤ S := S.2 a ha b hbS hab L hL haL hbL
    rcases hLS.lt_or_eq with hlt' | heq
    · have := height_strictMono hlt' (by rw [height_lineFlat]; exact ENat.natCast_lt_top 2)
      rw [height_lineFlat, h] at this; exact absurd this (lt_irrefl _)
    · rw [← heq]; rfl
  · rintro ⟨L, hL, hSL⟩
    have : S = lineFlat hP hL := Subtype.ext hSL
    rw [this, height_lineFlat]

theorem rank_lineFlat (hP : IsProjectiveSpace ℒ) {L : Set P} (hL : L ∈ ℒ) :
    rank (lineFlat hP hL) = 2 := by simp [rank, height_lineFlat hP hL]

/-- **Rank formula** for flats of a projective space of dimension `r`:
`rank (A ⊔ B) + rank (A ⊓ B) = rank A + rank B`, with `rank ⊥ = 0`, points of rank one, lines of
rank two and the whole space of rank `r + 1`. -/
theorem rankFormula_flats (hP : IsProjectiveSpace ℒ) {r : ℕ} (hd : HasProjDim ℒ r)
    (A B : Flat ℒ) :
    rank (A ⊔ B) + rank (A ⊓ B) = rank A + rank B ∧ rank (⊥ : Flat ℒ) = 0 ∧
      (∀ p, rank (pt ℒ p) = 1) ∧ (∀ L (hL : L ∈ ℒ), rank (lineFlat hP hL) = 2) ∧
      rank (⊤ : Flat ℒ) = r + 1 := by
  have := isModularLattice hP
  have htop := hasProjDim_iff_height.1 hd
  refine ⟨rankFormula A B (height_ne_top_of_le le_top (by rw [htop]; exact ENat.natCast_ne_top _)),
    rank_bot, rank_pt, fun L hL => rank_lineFlat hP hL, ?_⟩
  simp only [rank, htop]; rfl

end ProjectiveFaces.Incidence
