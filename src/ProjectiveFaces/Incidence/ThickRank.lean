module

public import ProjectiveFaces.Incidence.PlaneRestriction
public import ProjectiveFaces.Hull.Exact

/-!
# Bodies whose faces form a projective plane

`thickRank_iff_flats`: for a compact convex set `K ⊆ ℝ^N`, the faces of `K` form a projective
plane in the sense of `PlaneFaces K` (Definition 2.2) exactly when the face lattice of `K` is order
isomorphic to the lattice of flats of a projective space of dimension two (every line of which has
at least three points). In the forward direction the points are the extreme points of `K` and the
lines are the sets of extreme points in the line faces; the converse is `planeRestriction` for the
whole space.

Along the way: in a projective space in which any two lines meet, every flat is empty, a point,
a line or the whole space, and the dimension is two as soon as some line is not the whole space
(`flat_cases_of_meet`, `hasProjDim_two_of_meet`).
-/

@[expose] public section

namespace ProjectiveFaces.Incidence

open Set Order ProjectiveFacesTargets

section Abstract

variable {P : Type} {ℒ : Set (Set P)}

/-- In a projective space in which any two lines meet, every flat is empty, a point, a line or the
whole space. -/
theorem flat_cases_of_meet (hP : IsProjectiveSpace ℒ)
    (hmeet : ∀ L₁ ∈ ℒ, ∀ L₂ ∈ ℒ, (L₁ ∩ L₂).Nonempty) {S : Set P} (hS : IsFlat ℒ S) :
    S = ∅ ∨ (∃ p, S = {p}) ∨ S ∈ ℒ ∨ S = univ := by
  by_cases hsub : S.Subsingleton
  · rcases hsub.eq_empty_or_singleton with h | ⟨p, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨p, h⟩)
  obtain ⟨p, hp, q, hq, hpq⟩ := not_subsingleton_iff.1 hsub
  have hMS : pj ℒ p q ⊆ S := pj_subset hS hp hq
  by_cases hSM : S ⊆ pj ℒ p q
  · exact Or.inr (Or.inr (Or.inl (by rw [Subset.antisymm hSM hMS]; exact pj_mem hP hpq)))
  obtain ⟨r, hr, hrM⟩ := not_subset.1 hSM
  refine Or.inr (Or.inr (Or.inr (eq_univ_of_forall fun z => ?_)))
  by_cases hzM : z ∈ pj ℒ p q
  · exact hMS hzM
  by_cases hzr : z = r
  · exact hzr ▸ hr
  obtain ⟨m, hmN, hmM⟩ := hmeet _ (pj_mem hP hzr) _ (pj_mem hP hpq)
  have hmr : m ≠ r := fun e => hrM (e ▸ hmM)
  have hmS : m ∈ S := hMS hmM
  have hN : pj ℒ m r = pj ℒ z r :=
    pj_eq_line hP hmr (pj_mem hP hzr) hmN (mem_pj_right hP)
  exact pj_subset hS hmS hr (hN ▸ mem_pj_left)

/-- A projective space in which any two lines meet, with some line not the whole space, has
dimension two. -/
theorem hasProjDim_two_of_meet (hP : IsProjectiveSpace ℒ)
    (hmeet : ∀ L₁ ∈ ℒ, ∀ L₂ ∈ ℒ, (L₁ ∩ L₂).Nonempty) {L₀ : Set P} (hL₀ : L₀ ∈ ℒ)
    (hne : L₀ ≠ univ) : HasProjDim ℒ 2 := by
  rw [hasProjDim_iff_height]
  have h3 : height (⊤ : Flat ℒ) = 3 := by
    rw [height_eq_iSup_lt_height]
    apply le_antisymm
    · refine iSup₂_le fun y hy => ?_
      rcases flat_cases_of_meet hP hmeet y.2 with h | ⟨p, h⟩ | h | h
      · rw [show y = ⊥ from eq_bot_iff_coe.2 h]; simp
      · rw [show y = pt ℒ p from Subtype.ext h, height_pt]; norm_num
      · rw [show y = lineFlat hP h from rfl, height_lineFlat]; norm_num
      · exact absurd (Subtype.ext (h.trans coe_top.symm)) hy.ne
    · refine le_iSup₂_of_le (lineFlat hP hL₀) ?_ (by rw [height_lineFlat]; norm_num)
      refine lt_top_iff_ne_top.2 fun h => hne ?_
      have := congrArg Subtype.val h
      rwa [coe_top] at this
  rw [h3]; rfl

end Abstract

section Faces

variable {N : ℕ} {K : Set (U N)}

/-- The points of the projective plane of `K`: its extreme points. -/
abbrev ExtPt (K : Set (U N)) : Type := ↥(extremePoints ℝ K)

/-- The lines of the projective plane of `K`: the sets of extreme points in the line faces. -/
def extLines (K : Set (U N)) : Set (Set (ExtPt K)) :=
  {M | ∃ L, IsLineFace K L ∧ M = {x : ExtPt K | (x : U N) ∈ L}}

theorem extLines_inj (hK : PlaneFaces K) {L L' : Set (U N)} (hL : IsLineFace K L)
    (hL' : IsLineFace K L')
    (h : {x : ExtPt K | (x : U N) ∈ L} = {x : ExtPt K | (x : U N) ∈ L'}) : L = L' := by
  by_contra hne
  obtain ⟨a, b, -, ha, hb, -, haL, hbL, -, hab, -, -⟩ := hK.2.2.2.1 L hL
  have haL' : (⟨a, ha⟩ : ExtPt K) ∈ {x : ExtPt K | (x : U N) ∈ L'} := h ▸ haL
  have hbL' : (⟨b, hb⟩ : ExtPt K) ∈ {x : ExtPt K | (x : U N) ∈ L'} := h ▸ hbL
  obtain ⟨p, -, hu⟩ := hK.2.2.1 L L' hL hL' hne
  exact hab ((hu a ⟨ha, haL, haL'⟩).trans (hu b ⟨hb, hbL, hbL'⟩).symm)

theorem extLines_meet (hK : PlaneFaces K) :
    ∀ M₁ ∈ extLines K, ∀ M₂ ∈ extLines K, (M₁ ∩ M₂).Nonempty := by
  rintro _ ⟨L, hL, rfl⟩ _ ⟨L', hL', rfl⟩
  by_cases hLL : L = L'
  · subst hLL
    obtain ⟨a, -, -, ha, -, -, haL, -⟩ := hK.2.2.2.1 L hL
    exact ⟨⟨a, ha⟩, haL, haL⟩
  · obtain ⟨p, ⟨hp, hpL, hpL'⟩, -⟩ := hK.2.2.1 L L' hL hL' hLL
    exact ⟨⟨p, hp⟩, hpL, hpL'⟩

theorem isProjectiveSpace_extLines (hK : PlaneFaces K) : IsProjectiveSpace (extLines K) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    have hab' : (a : U N) ≠ b := fun e => hab (Subtype.ext e)
    obtain ⟨L, ⟨hL, haL, hbL⟩, hu⟩ := hK.2.1 a a.2 b b.2 hab'
    refine ⟨{x : ExtPt K | (x : U N) ∈ L}, ⟨⟨L, hL, rfl⟩, haL, hbL⟩, ?_⟩
    rintro _ ⟨⟨L', hL', rfl⟩, haL', hbL'⟩
    rw [hu L' ⟨hL', haL', hbL'⟩]
  · rintro _ ⟨L, hL, rfl⟩
    obtain ⟨a, b, c, ha, hb, hc, haL, hbL, hcL, hab, hac, hbc⟩ := hK.2.2.2.1 L hL
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, haL, hbL, hcL, ?_, ?_, ?_⟩ <;>
      intro e <;> simp_all
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L₃ hL₃ L₄ hL₄ _ _ _ _
    exact extLines_meet hK L₃ hL₃ L₄ hL₄

/-- The extreme points of `K` in a face. -/
def extOf (F : Set (U N)) : Set (ExtPt K) := {x : ExtPt K | (x : U N) ∈ F}

theorem isFlat_extOf (hK : PlaneFaces K) (F : Face K) :
    IsFlat (extLines K) (extOf F.1) := by
  rcases F.1.eq_empty_or_nonempty with he | hne
  · intro a ha; simp [extOf, he] at ha
  by_cases hFK : F.1 = K
  · intro a _ b _ _ L _ _ _ x _
    simp only [extOf, mem_ofPred_eq, hFK]; exact x.2.1
  rcases hK.1 F.1 F.2 hne hFK with ⟨-, p, hp⟩ | hline
  · intro a ha b hb hab
    simp only [extOf, mem_ofPred_eq, hp, mem_singleton_iff] at ha hb
    exact absurd (Subtype.ext (ha.trans hb.symm)) hab
  · rintro a ha b hb hab _ ⟨L, hL, rfl⟩ haL hbL
    have hab' : (a : U N) ≠ b := fun e => hab (Subtype.ext e)
    obtain ⟨L₀, -, hu⟩ := hK.2.1 a a.2 b b.2 hab'
    have h1 := hu L ⟨hL, haL, hbL⟩
    have h2 := hu F.1 ⟨hline, ha, hb⟩
    intro x hx
    show (x : U N) ∈ F.1
    rw [h2, ← h1]; exact hx

/-- **Projective planes of faces.** For a compact convex `K ⊆ ℝ^N`, the faces of `K` form a
projective plane (`PlaneFaces K`, Definition 2.2) iff the face lattice of `K` is order isomorphic
to the lattice of flats of a projective space of dimension two; the projective-space axioms
include at least three points on every line. -/
theorem thickRank_iff_flats (hKc : IsCompact K) (hK : Convex ℝ K) :
    PlaneFaces K ↔ ∃ (P : Type) (ℒ : Set (Set P)), IsProjectiveSpace ℒ ∧ HasProjDim ℒ 2 ∧
      Nonempty (Flat ℒ ≃o Face K) := by
  constructor
  · intro hPF
    have hP := isProjectiveSpace_extLines hPF
    refine ⟨ExtPt K, extLines K, hP, ?_, ?_⟩
    · obtain ⟨L, L', hL, hL', hne⟩ := hPF.2.2.2.2
      obtain ⟨a, b, -, ha, hb, -, haL', hbL', -, hab, -, -⟩ := hPF.2.2.2.1 L' hL'
      obtain ⟨p, -, hu⟩ := hPF.2.2.1 L L' hL hL' hne
      have hnot : ¬ (a ∈ L ∧ b ∈ L) := fun ⟨haL, hbL⟩ =>
        hab ((hu a ⟨ha, haL, haL'⟩).trans (hu b ⟨hb, hbL, hbL'⟩).symm)
      refine hasProjDim_two_of_meet hP (extLines_meet hPF) ⟨L, hL, rfl⟩ fun hU => hnot ⟨?_, ?_⟩
      · have : (⟨a, ha⟩ : ExtPt K) ∈ ({x : ExtPt K | (x : U N) ∈ L} : Set (ExtPt K)) :=
          hU ▸ mem_univ _
        exact this
      · have : (⟨b, hb⟩ : ExtPt K) ∈ ({x : ExtPt K | (x : U N) ∈ L} : Set (ExtPt K)) :=
          hU ▸ mem_univ _
        exact this
    · let φ : Face K → Flat (extLines K) := fun F => ⟨extOf F.1, isFlat_extOf hPF F⟩
      have hle : ∀ F G : Face K, φ F ≤ φ G ↔ F ≤ G := by
        intro F G
        refine ⟨fun hFG => ?_, fun hFG x hx => hFG hx⟩
        have hFc : IsCompact F.1 := hKc.of_isClosed_subset
          (ProjectiveFaces.Faces.isClosed_face hKc.isClosed F.2.2 F.2.1) F.2.2.subset
        have hhull := ProjectiveFaces.Hull.exactExt hFc F.2.1
        show F.1 ⊆ G.1
        rw [← hhull, F.2.2.extremePoints_eq]
        refine convexHull_min ?_ G.2.1
        rintro x ⟨hxF, hxK⟩
        exact hFG (show (⟨x, hxK⟩ : ExtPt K) ∈ extOf F.1 from hxF)
      have hsurj : Function.Surjective φ := by
        intro S
        rcases flat_cases_of_meet hP (extLines_meet hPF) S.2 with h | ⟨p, h⟩ | ⟨L, hL, h⟩ | h
        · refine ⟨⟨∅, isFace_empty K⟩, Subtype.ext ?_⟩
          rw [h]; ext x; simp [φ, extOf]
        · refine ⟨⟨{(p : U N)}, convex_singleton _, isExtreme_singleton.2 p.2⟩, Subtype.ext ?_⟩
          rw [h]; ext x; simp [φ, extOf, Subtype.ext_iff]
        · exact ⟨⟨L, hL.1.1, hL.1.2⟩, Subtype.ext h.symm⟩
        · refine ⟨⟨K, isFace_self hK⟩, Subtype.ext ?_⟩
          rw [h]; ext x; simp only [φ, extOf, mem_ofPred_eq, mem_univ, iff_true]; exact x.2.1
      exact ⟨(OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff φ hle) hsurj).symm⟩
  · rintro ⟨P, ℒ, hP, hd, ⟨h⟩⟩
    have hQ : height (⊤ : Flat ℒ) = 3 := by rw [hasProjDim_iff_height.1 hd]; rfl
    have := planeRestriction hP hKc h hQ
    rwa [coe_top_face h hK] at this

end Faces

end ProjectiveFaces.Incidence
