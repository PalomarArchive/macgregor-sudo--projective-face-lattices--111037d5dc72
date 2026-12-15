module

public import ProjectiveFaces.Frame.Basic

/-!
# Lemma 5.1: hyperplane faces have a unique exposing functional

Let the faces of a compact convex set `K` form the lattice of flats of a projective space of
dimension `r ≥ 2`. Every hyperplane face (the face of a coatom flat) has an exposing functional
(Lemma 2.1, `exists_isExposing`), unique up to a positive factor on the lifted span of `K`
(`uniqueHyperplaneSupport`).

The proof follows the paper: normalize both functionals at an extreme point `p` off the face.
The line face through `p` and any other extreme point `x` meets the hyperplane face in one point,
where it is smooth (Proposition 3.5 in a plane face), so both functionals are proportional on the
lifted span of that line face; the lifted extreme points span.
-/

@[expose] public section

namespace ProjectiveFaces.Frame

open Set Module Order
open ProjectiveFacesTargets
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence
open ProjectiveFaces.Projection (spanLift)

variable {N : ℕ} {K : Set (U N)} {P : Type} {ℒ : Set (Set P)} {r : ℕ}

/-- **Lemma 2.1 for hyperplane faces.** The face of a hyperplane (a coatom flat other than the
empty flat) has an exposing functional. -/
theorem exists_isExposing (hcv : Convex ℝ K) (hf : Flat ℒ ≃o Face K) {H : Flat ℒ}
    (hH : IsCoatom H) (hH0 : H ≠ ⊥) : ∃ g, IsExposing K (hf H).1 g := by
  have hne : (hf H).1.Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, coe_eq_empty_iff hf]; exact hH0
  have hHK : (hf H).1 ≠ K := by
    intro he; apply hH.1; apply (coe_inj_iff hf).1; rw [he, coe_top_face hf hcv]
  have hmax : ∀ G : Set (U N), Convex ℝ G → IsExtreme ℝ K G → (hf H).1 ⊆ G →
      G = (hf H).1 ∨ G = K := by
    intro G hGc hG hsub
    have hT : (hf (hf.symm ⟨G, hGc, hG⟩)).1 = G := by simp
    rw [← hT] at hsub
    rcases hH.le_iff.1 ((coe_le_coe_iff hf).1 hsub) with h | h
    · right; rw [← hT, h, coe_top_face hf hcv]
    · left; rw [← hT, h]
  obtain ⟨g, -, h1, h2⟩ := ProjectiveFaces.Faces.exposeCoatom hcv (face_convex hf H) (hf H).2.2
    hne hHK hmax
  exact ⟨g, h1, h2⟩

/-- **Lemma 5.1.** Let `K` be compact and convex, with faces forming the flats of a projective
space of dimension `r ≥ 2` (each line having at least three points). Each hyperplane face has a
unique exposing functional up to positive scale: two exposing functionals `g`, `g'` of the face
of a coatom flat `H` satisfy `g' = c g` on the lifted span of `K` for some `c > 0`. -/
theorem uniqueHyperplaneSupport (hP : IsProjectiveSpace ℒ) (hKc : IsCompact K)
    (hcv : Convex ℝ K) (hd : HasProjDim ℒ r) (hr : 2 ≤ r) (hf : Flat ℒ ≃o Face K)
    {H : Flat ℒ} (hH : IsCoatom H) {g g' : ℝ × U N →ₗ[ℝ] ℝ} (hg : IsExposing K (hf H).1 g)
    (hg' : IsExposing K (hf H).1 g') : ∃ c : ℝ, 0 < c ∧ ∀ z ∈ spanLift K, g' z = c * g z := by
  have := isModularLattice hP
  obtain ⟨b, hb, -, hbH⟩ := exists_atom_le_not_le hH.lt_top
  obtain ⟨a₀, rfl⟩ := isAtom_iff.1 hb
  obtain ⟨p₀, hp₀⟩ := exists_vertex hf hKc a₀
  have hp₀K : p₀ ∈ K := (vertex_extreme hf hp₀).1
  have hp₀H : p₀ ∉ (hf H).1 := fun h => hbH ((mem_face_iff_le hf hp₀ H).1 h)
  have hgp := hg.pos (face_convex hf H) hp₀K hp₀H
  have hg'p := hg'.pos (face_convex hf H) hp₀K hp₀H
  -- the cross identity at every extreme point
  have hcross : ∀ x ∈ K.extremePoints ℝ,
      g (liftPt p₀) * g' (liftPt x) = g' (liftPt p₀) * g (liftPt x) := by
    intro x hx
    obtain ⟨A, hA, hAx⟩ := exists_isAtom_of_extreme hf hKc hx
    obtain ⟨ax, rfl⟩ := isAtom_iff.1 hA
    by_cases hxH : pt ℒ ax ≤ H
    · have hxH' : x ∈ (hf H).1 := (mem_face_iff_le hf hAx H).2 hxH
      rw [hg.zero_of_mem hxH', hg'.zero_of_mem hxH']; ring
    by_cases hxa : ax = a₀
    · subst hxa
      have : x = p₀ := by rw [hAx] at hp₀; exact singleton_eq_singleton_iff.1 hp₀
      rw [this]; ring
    set S := pt ℒ a₀ ⊔ pt ℒ ax
    have hS2 : rank S = 2 := rank_atom_sup_atom (isAtom_pt a₀) (isAtom_pt ax)
      (fun e => hxa (pt_injective e).symm) (height_ne_top' hd _)
    have hSH : S ⊔ H = ⊤ := by
      rw [sup_comm]; exact sup_eq_top_of_coatom hH (fun h => hbH (le_sup_left.trans h))
    have hrk := rankFormula S H (height_ne_top' hd _)
    rw [hSH, rank_top hd, hS2, rank_of_isCoatom hP hd hH] at hrk
    obtain ⟨t, ht⟩ := exists_pt_of_rank_one hd (show rank (S ⊓ H) = 1 by omega)
    obtain ⟨t₀, ht₀⟩ := exists_vertex hf hKc t
    have htS : t ∈ (S : Set P) := by
      have : pt ℒ t ≤ S := ht ▸ inf_le_left
      exact pt_le_iff.1 this
    have ht₀H : t₀ ∈ (hf H).1 := (mem_face_iff_le hf ht₀ H).2 (ht ▸ inf_le_right)
    have hsm := smoothAt_vertex hf hP hKc hd hr hS2 htS ht₀
    have hp₀S : p₀ ∈ (hf S).1 := (mem_face_iff_le hf hp₀ S).2 le_sup_left
    have hxS : x ∈ (hf S).1 := (mem_face_iff_le hf hAx S).2 le_sup_right
    exact cross_of_smooth hsm (fun y hy => hg.nonneg (face_subset hf S hy)) (hg.zero_of_mem ht₀H)
      (fun y hy => hg'.nonneg (face_subset hf S hy)) (hg'.zero_of_mem ht₀H)
      (Submodule.subset_span (mem_image_of_mem _ hp₀S))
      (Submodule.subset_span (mem_image_of_mem _ hxS))
  -- extend by linearity
  set φ : ℝ × U N →ₗ[ℝ] ℝ := g (liftPt p₀) • g' - g' (liftPt p₀) • g
  have hφ : spanLift K ≤ LinearMap.ker φ := by
    refine (spanLift_le_ext hKc hcv).trans ?_
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    show φ (liftPt x) = 0
    simp only [φ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hcross x hx]; ring
  refine ⟨g' (liftPt p₀) / g (liftPt p₀), div_pos hg'p hgp, fun z hz => ?_⟩
  have h0 : φ z = 0 := hφ hz
  simp only [φ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h0
  field_simp
  linarith

end ProjectiveFaces.Frame
