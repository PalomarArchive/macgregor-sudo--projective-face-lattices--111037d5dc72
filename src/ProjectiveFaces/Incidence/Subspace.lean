module

public import ProjectiveFaces.Incidence.Transport

/-!
# Flats below a flat form a projective space

For a flat `S` of a projective space `(P, ℒ)`, the points of `S` with the lines of `ℒ` contained in
`S` form a projective space (`isProjectiveSpace_restrict`), whose lattice of flats is the interval
`[∅, S]` (`restrictIso`). If `S` has height `r + 1`, this space has dimension `r`
(`hasProjDim_restrict`).

For faces: if the flats of `(P, ℒ)` are order isomorphic to the faces of `K` by `h`, then the
flats of the restriction to `S` are order isomorphic to the faces of the face `h S`
(`subspaceFaces`), since the faces of a face are the faces of `K` inside it.
-/

@[expose] public section

namespace ProjectiveFaces.Incidence

open Set Order ProjectiveFacesTargets

variable {P : Type} {ℒ : Set (Set P)}

/-- The lines of `ℒ` contained in `S`, as sets of points of `S`. -/
def restrictLines (ℒ : Set (Set P)) (S : Set P) : Set (Set S) :=
  {M | ∃ L ∈ ℒ, L ⊆ S ∧ M = Subtype.val ⁻¹' L}

/-- The points of a flat with the lines inside it form a projective space. -/
theorem isProjectiveSpace_restrict (hP : IsProjectiveSpace ℒ) {S : Set P} (hS : IsFlat ℒ S) :
    IsProjectiveSpace (restrictLines ℒ S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    have hab' : (a : P) ≠ b := fun e => hab (Subtype.ext e)
    obtain ⟨L, hL, haL, hbL⟩ := exists_line hP hab'
    have hLS : L ⊆ S := hS a a.2 b b.2 hab' L hL haL hbL
    refine ⟨Subtype.val ⁻¹' L, ⟨⟨L, hL, hLS, rfl⟩, haL, hbL⟩, ?_⟩
    rintro _ ⟨⟨L', hL', -, rfl⟩, haL', hbL'⟩
    rw [(hP.1 a b hab').unique ⟨hL', haL', hbL'⟩ ⟨hL, haL, hbL⟩]
  · rintro _ ⟨L, hL, hLS, rfl⟩
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := hP.2.1 L hL
    refine ⟨⟨a, hLS ha⟩, ⟨b, hLS hb⟩, ⟨c, hLS hc⟩, ha, hb, hc, ?_, ?_, ?_⟩ <;>
      intro e <;> simp_all
  · rintro a b c e hab hac hae hbc hbe hce _ ⟨L₁, hL₁, -, rfl⟩ _ ⟨L₂, hL₂, -, rfl⟩ ha₁ hb₁ hc₂ he₂
      ⟨y, hy₁, hy₂⟩ _ ⟨L₃, hL₃, hL₃S, rfl⟩ _ ⟨L₄, hL₄, -, rfl⟩ ha₃ hc₃ hb₄ he₄
    have ne : ∀ {u v : S}, u ≠ v → (u : P) ≠ v := fun h e => h (Subtype.ext e)
    obtain ⟨z, hz₃, hz₄⟩ := hP.2.2 a b c e (ne hab) (ne hac) (ne hae) (ne hbc) (ne hbe) (ne hce)
      L₁ hL₁ L₂ hL₂ ha₁ hb₁ hc₂ he₂ ⟨y, hy₁, hy₂⟩ L₃ hL₃ L₄ hL₄ ha₃ hc₃ hb₄ he₄
    exact ⟨⟨z, hL₃S hz₃⟩, hz₃, hz₄⟩

/-- The flats of the restriction to a flat `S` are the flats of `ℒ` inside `S`. -/
def restrictIso (S : Flat ℒ) :
    Flat (restrictLines ℒ (S : Set P)) ≃o Set.Iic S where
  toFun T := ⟨⟨Subtype.val '' (T : Set (S : Set P)), by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab L hL haL hbL x hx
      have hab' : a ≠ b := fun e => hab (e ▸ rfl)
      have hLS : L ⊆ (S : Set P) := S.2 a a.2 b b.2 hab L hL haL hbL
      have := T.2 a ha b hb hab' (Subtype.val ⁻¹' L) ⟨L, hL, hLS, rfl⟩ haL hbL
      exact ⟨⟨x, hLS hx⟩, this hx, rfl⟩⟩, by
      rintro _ ⟨a, -, rfl⟩; exact a.2⟩
  invFun U := ⟨Subtype.val ⁻¹' ((U : Flat ℒ) : Set P), by
      rintro a ha b hb hab _ ⟨L, hL, hLS, rfl⟩ haL hbL x hx
      exact (U : Flat ℒ).2 a ha b hb (fun e => hab (Subtype.ext e)) L hL haL hbL hx⟩
  left_inv T := Subtype.ext (Set.preimage_image_eq _ Subtype.val_injective)
  right_inv U := by
    apply Subtype.ext; apply Subtype.ext
    show Subtype.val '' (Subtype.val ⁻¹' ((U : Flat ℒ) : Set P)) = ((U : Flat ℒ) : Set P)
    rw [Subtype.image_preimage_coe]
    exact inter_eq_right.2 U.2
  map_rel_iff' {T T'} := by
    show Subtype.val '' (T : Set (S : Set P)) ⊆ Subtype.val '' (T' : Set (S : Set P)) ↔ T ≤ T'
    exact Set.image_subset_image_iff Subtype.val_injective

theorem height_top_Iic {L : Type*} [PartialOrder L] (x : L) :
    height (⊤ : Set.Iic x) = height x := by
  rw [height_eq_of_strictMono (fun y : Set.Iic x => (y : L)) (fun _ _ h => h) ?_ ⊤, Set.Iic.coe_top]
  intro a b hb
  exact ⟨⟨b, hb.le.trans a.2⟩, hb, rfl⟩

/-- If a flat `S` has height `r + 1`, the projective space of its points and lines has dimension
`r`. -/
theorem hasProjDim_restrict (hP : IsProjectiveSpace ℒ) (S : Flat ℒ) {r : ℕ}
    (hS : height S = r + 1) : HasProjDim (restrictLines ℒ (S : Set P)) r := by
  rw [hasProjDim_iff_height, ← height_orderIso (restrictIso S), OrderIso.map_top,
    height_top_Iic, hS]

/-- An order isomorphism restricts to the intervals below corresponding elements. -/
def iicIso {α β : Type*} [PartialOrder α] [PartialOrder β] (e : α ≃o β) (x : α) :
    Set.Iic x ≃o Set.Iic (e x) where
  toFun y := ⟨e y, e.monotone y.2⟩
  invFun z := ⟨e.symm z, e.symm_apply_le.2 z.2⟩
  left_inv y := Subtype.ext (e.symm_apply_apply y)
  right_inv z := Subtype.ext (e.apply_symm_apply z)
  map_rel_iff' := e.le_iff_le

section Faces

variable {N : ℕ} {K : Set (U N)}

/-- The faces of `K` below a face `F` are the faces of `F`. -/
def faceIicIso (F : Face K) : Set.Iic F ≃o Face F.1 where
  toFun G := ⟨G.1.1, (isFaceOf_iff F).2 ⟨G.1.2, G.2⟩⟩
  invFun G := ⟨⟨G.1, ((isFaceOf_iff F).1 G.2).1⟩, ((isFaceOf_iff F).1 G.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- **Intervals of the face lattice.** If the flats of a projective space are order isomorphic to
the faces of `K`, then for every flat `S` the points of `S` with the lines inside `S` form a
projective space whose flats are order isomorphic to the faces of the face `h S`; if `S` has
height `r + 1`, this space has dimension `r`. -/
theorem subspaceFaces (hP : IsProjectiveSpace ℒ) (h : Flat ℒ ≃o Face K) (S : Flat ℒ) :
    IsProjectiveSpace (restrictLines ℒ (S : Set P)) ∧
      Nonempty (Flat (restrictLines ℒ (S : Set P)) ≃o Face (h S).1) ∧
      ∀ r : ℕ, height S = r + 1 → HasProjDim (restrictLines ℒ (S : Set P)) r :=
  ⟨isProjectiveSpace_restrict hP S.2,
    ⟨((restrictIso S).trans (iicIso h S)).trans (faceIicIso (h S))⟩,
    fun _ hr => hasProjDim_restrict hP S hr⟩

end Faces

end ProjectiveFaces.Incidence
