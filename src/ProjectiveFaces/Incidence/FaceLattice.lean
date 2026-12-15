module

public import ProjectiveFaces.Incidence.Transport
public import ProjectiveFaces.Split.Atoms

/-!
# The face lattice of a body with projective incidence

Let `(P, ℒ)` be a projective space and `h` an order isomorphism from its flats onto the faces of a
compact set `K ⊆ ℝ^N`.

* `faceModular`: the face lattice is modular (`FaceModular K`).
* `pointFace_iff`: the faces `h {p}` are exactly the singletons of extreme points of `K`.
* `lineFace_iff`: the faces `h L`, `L ∈ ℒ`, are exactly the faces of height two.
* `face_le_of_extreme`: a face is determined by its extreme points (atomistic face lattice).
* `atomRel_flats`, `exists_third_point`: irreducibility, i.e. one class of atoms: the line through
  two distinct points has a third point, so the join of two point faces contains a third.
* `height_top_face`: if `HasProjDim ℒ r`, the face lattice has height `r + 1`.
* `basisJoin_flats`, `exists_frame_flats`: `r + 1` independent points of a projective space of
  dimension `r` span it, and two distinct points extend to such a frame.
-/

@[expose] public section

namespace ProjectiveFaces.Incidence

open Set Order ProjectiveFacesTargets

variable {P : Type} {ℒ : Set (Set P)}

/-- **Irreducibility**: two points of a projective space are equal or their line has a third
point; in lattice terms any two atoms of the lattice of flats are related. -/
theorem atomRel_flats (hP : IsProjectiveSpace ℒ) {a b : Flat ℒ} (ha : IsAtom a) (hb : IsAtom b) :
    ProjectiveFaces.Split.atomRel a b := by
  obtain ⟨p, rfl⟩ := isAtom_iff.1 ha
  obtain ⟨q, rfl⟩ := isAtom_iff.1 hb
  by_cases hpq : p = q
  · exact Or.inl (by rw [hpq])
  right
  obtain ⟨x, y, z, hxL, hyL, hzL, hxy, hxz, hyz⟩ := hP.2.1 _ (pj_mem hP hpq)
  have key : ∃ c ∈ pj ℒ p q, c ≠ p ∧ c ≠ q := by
    by_contra hcon
    push Not at hcon
    have hx' := hcon x hxL
    have hy' := hcon y hyL
    have hz' := hcon z hzL
    by_cases hxp : x = p
    · exact hyz ((hy' (by rw [← hxp]; exact Ne.symm hxy)).trans
        (hz' (by rw [← hxp]; exact Ne.symm hxz)).symm)
    · have hxq := hx' hxp
      by_cases hyp : y = p
      · exact hxz (hxq.trans (hz' (by rw [← hyp]; exact Ne.symm hyz)).symm)
      · exact hxy (hxq.trans (hy' hyp).symm)
  obtain ⟨c, hc, hcp, hcq⟩ := key
  refine ⟨pt ℒ c, isAtom_pt c, pt_injective.ne hcp, pt_injective.ne hcq, ?_⟩
  rw [pt_le_iff, coe_pt_sup_pt hP]; exact hc

/-- In a projective space of dimension `r`, `r + 1` independent points span the whole space. -/
theorem basisJoin_flats (hP : IsProjectiveSpace ℒ) {r : ℕ} (hd : HasProjDim ℒ r)
    (f : Fin (r + 1) → P) (hi : iSupIndep fun i => pt ℒ (f i)) : ⨆ i, pt ℒ (f i) = ⊤ := by
  have := isModularLattice hP
  have htop := hasProjDim_iff_height.1 hd
  have hfin : height (⊤ : Flat ℒ) ≠ ⊤ := by rw [htop]; exact ENat.natCast_ne_top _
  refine basisJoin_fin hfin _ (fun i => isAtom_pt _) hi ?_
  simp only [rank, htop]; rfl

/-- In a projective space of dimension `r`, two distinct points extend to a frame: `r + 1`
independent points spanning the space. -/
theorem exists_frame_flats (hP : IsProjectiveSpace ℒ) {r : ℕ} (hd : HasProjDim ℒ r) {p q : P}
    (hpq : p ≠ q) :
    ∃ T : Finset (Flat ℒ), pt ℒ p ∈ T ∧ pt ℒ q ∈ T ∧ (∀ a ∈ T, ∃ x, a = pt ℒ x) ∧
      sSupIndep (↑T : Set (Flat ℒ)) ∧ T.card = r + 1 ∧ sSup (↑T : Set (Flat ℒ)) = ⊤ := by
  have := isModularLattice hP
  have htop := hasProjDim_iff_height.1 hd
  have hfin : height (⊤ : Flat ℒ) ≠ ⊤ := by rw [htop]; exact ENat.natCast_ne_top _
  obtain ⟨T, h1, h2, h3, h4, h5, h6⟩ :=
    exists_frame hfin (isAtom_pt p) (isAtom_pt q) (pt_injective.ne hpq)
  refine ⟨T, h1, h2, fun a ha => isAtom_iff.1 (h3 a ha), h4, ?_, h6⟩
  rw [h5]; simp only [rank, htop]; rfl

section Faces

variable {N : ℕ} {K : Set (U N)}

/-- The face lattice of `K` is modular when it is order isomorphic to the flats of a projective
space. -/
theorem faceModular (hP : IsProjectiveSpace ℒ) (h : Flat ℒ ≃o Face K) : FaceModular K := by
  have := isModularLattice hP
  exact faceModular_of_orderIso h

/-- The point faces `h {p}` are exactly the singletons of extreme points of `K`. -/
theorem pointFace_iff (hKc : IsCompact K) (h : Flat ℒ ≃o Face K) (F : Face K) :
    (∃ x ∈ extremePoints ℝ K, F.1 = {x}) ↔ ∃ p, F = h (pt ℒ p) := by
  constructor
  · rintro ⟨x, hx, hF⟩
    obtain ⟨a, ha, hax⟩ := exists_isAtom_of_extreme h hKc hx
    obtain ⟨p, rfl⟩ := isAtom_iff.1 ha
    exact ⟨p, Subtype.ext (hF.trans hax.symm)⟩
  · rintro ⟨p, rfl⟩
    exact exists_extreme_of_isAtom h hKc (isAtom_pt p)

/-- The faces `h L` of the lines `L ∈ ℒ` are exactly the faces of height two. -/
theorem lineFace_iff (hP : IsProjectiveSpace ℒ) (h : Flat ℒ ≃o Face K) (F : Face K) :
    (∃ L, ∃ hL : L ∈ ℒ, F = h (lineFlat hP hL)) ↔ height F = 2 := by
  rw [← h.apply_symm_apply F, height_orderIso, height_eq_two_iff hP]
  constructor
  · rintro ⟨L, hL, he⟩
    rw [h.apply_eq_iff_eq] at he
    exact ⟨L, hL, by rw [he]; rfl⟩
  · rintro ⟨L, hL, he⟩
    exact ⟨L, hL, by rw [h.apply_eq_iff_eq]; exact Subtype.ext he⟩

/-- **Atomistic face lattice**: a face lies in another as soon as its extreme points do. -/
theorem face_le_of_extreme (hKc : IsCompact K) (h : Flat ℒ ≃o Face K) {F G : Face K}
    (hFG : ∀ x ∈ extremePoints ℝ K, x ∈ F.1 → x ∈ G.1) : F ≤ G := by
  rw [← h.apply_symm_apply F, ← h.apply_symm_apply G, h.le_iff_le]
  intro p hp
  obtain ⟨x, hx, hpx⟩ := exists_extreme_of_isAtom h hKc (isAtom_pt (ℒ := ℒ) p)
  have hxF : x ∈ (h (pt ℒ p)).1 := by rw [hpx]; rfl
  have hle : h (pt ℒ p) ≤ F := by rw [← h.le_symm_apply]; exact pt_le_iff.2 hp
  have hxG := hFG x hx (hle hxF)
  rw [← h.apply_symm_apply G] at hxG
  have : ({x} : Set (U N)) ⊆ (h (h.symm G)).1 := singleton_subset_iff.2 hxG
  rw [← hpx, coe_le_coe_iff h] at this
  exact pt_le_iff.1 this

/-- **One class of points**: the join of two distinct point faces contains a third point face. -/
theorem exists_third_point (hP : IsProjectiveSpace ℒ) (hKc : IsCompact K) (h : Flat ℒ ≃o Face K)
    {x y : U N} (hx : x ∈ extremePoints ℝ K) (hy : y ∈ extremePoints ℝ K) (hxy : x ≠ y) :
    ∃ z ∈ extremePoints ℝ K, z ≠ x ∧ z ≠ y ∧ z ∈ faceJoin K {x} {y} := by
  obtain ⟨a, ha, hax⟩ := exists_isAtom_of_extreme h hKc hx
  obtain ⟨b, hb, hby⟩ := exists_isAtom_of_extreme h hKc hy
  have hab : a ≠ b := by rintro rfl; exact hxy (singleton_eq_singleton_iff.1 (hax.symm.trans hby))
  rcases atomRel_flats hP ha hb with he | ⟨c, hc, hca, hcb, hle⟩
  · exact absurd he hab
  obtain ⟨z, hz, hcz⟩ := exists_extreme_of_isAtom h hKc hc
  have hJ := faceJoin_eq h (h a) (h b)
  rw [hax, hby, h.symm_apply_apply, h.symm_apply_apply] at hJ
  refine ⟨z, hz, ?_, ?_, ?_⟩
  · intro e; apply hca; rw [← coe_inj_iff h, hcz, hax, e]
  · intro e; apply hcb; rw [← coe_inj_iff h, hcz, hby, e]
  · rw [hJ]
    have : (h c).1 ⊆ (h (a ⊔ b)).1 := (coe_le_coe_iff h).2 hle
    exact this (by rw [hcz]; rfl)

/-- If the projective space has dimension `r`, the face lattice has height `r + 1`. -/
theorem height_top_face (h : Flat ℒ ≃o Face K) {r : ℕ} (hd : HasProjDim ℒ r) :
    height (h ⊤) = r + 1 := by
  rw [height_orderIso, hasProjDim_iff_height.1 hd]

end Faces

end ProjectiveFaces.Incidence
