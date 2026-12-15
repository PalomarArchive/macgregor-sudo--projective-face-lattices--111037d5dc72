module

public import ProjectiveFaces.Incidence.Transport

/-!
# Planes of a projective space and plane faces

Let `Q` be a flat of rank three (a plane) in a projective space. Below `Q` every flat is empty, a
point, a line or `Q` itself; two distinct lines in `Q` meet in exactly one point; and `Q` contains
two distinct lines (`below_plane_cases`, `lines_meet_in_plane`, `exists_two_lines_in_plane`).

`planeRestriction`: if the flats of a projective space are order isomorphic to the faces of a
compact set `K ⊆ ℝ^N`, then the face corresponding to a plane is a body whose faces form a
projective plane in the sense of `PlaneFaces`, its line faces being the faces of the lines in the
plane.
-/

@[expose] public section

namespace ProjectiveFaces.Incidence

open Set Order ProjectiveFacesTargets

variable {P : Type} {ℒ : Set (Set P)}

section PlaneFlats

variable (hP : IsProjectiveSpace ℒ) {Q : Flat ℒ} (hQ : height Q = 3)
include hP hQ

omit hP in
theorem height_ne_top_of_le_plane {S : Flat ℒ} (hS : S ≤ Q) : height S ≠ ⊤ :=
  height_ne_top_of_le hS (by simp [hQ])

omit hP in
theorem rank_plane : rank Q = 3 := by simp [rank, hQ]

omit hP in
theorem below_plane_cases {S : Flat ℒ} (hS : S ≤ Q) :
    S = ⊥ ∨ (∃ p, S = pt ℒ p) ∨ rank S = 2 ∨ S = Q := by
  have hfin := height_ne_top_of_le_plane hQ hS
  have hr := rank_le_rank hS (height_ne_top_of_le_plane hQ le_rfl)
  rw [rank_plane hQ] at hr
  have hcases : rank S = 0 ∨ rank S = 1 ∨ rank S = 2 ∨ rank S = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · exact Or.inl ((rank_eq_zero_iff hfin).1 h0)
  · right; left
    apply height_eq_one_iff.1
    rw [← coe_rank hfin, h1]; rfl
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr (eq_of_le_of_rank_eq hS (height_ne_top_of_le_plane hQ le_rfl)
      (by rw [h3, rank_plane hQ]))))

omit hP in
theorem max_of_rank_two {S T : Flat ℒ} (hS2 : rank S = 2) (hST : S ≤ T) (hTQ : T ≤ Q) :
    T = S ∨ T = Q := by
  have hTfin := height_ne_top_of_le_plane hQ hTQ
  have h1 := rank_le_rank hST hTfin
  have h2 := rank_le_rank hTQ (height_ne_top_of_le_plane hQ le_rfl)
  rw [rank_plane hQ] at h2
  rcases (show rank T = 2 ∨ rank T = 3 by omega) with h | h
  · exact Or.inl (eq_of_le_of_rank_eq hST hTfin (by rw [h, hS2])).symm
  · exact Or.inr (eq_of_le_of_rank_eq hTQ (height_ne_top_of_le_plane hQ le_rfl)
      (by rw [h, rank_plane hQ]))

theorem rank_pt_sup_pt {p q : P} (hpq : p ≠ q) (hp : p ∈ (Q : Set P)) (hq : q ∈ (Q : Set P)) :
    rank (pt ℒ p ⊔ pt ℒ q) = 2 ∧ pt ℒ p ⊔ pt ℒ q ≤ Q := by
  have := isModularLattice hP
  have hle : pt ℒ p ⊔ pt ℒ q ≤ Q := sup_le (pt_le_iff.2 hp) (pt_le_iff.2 hq)
  exact ⟨rank_atom_sup_atom (isAtom_pt p) (isAtom_pt q) (pt_injective.ne hpq)
    (height_ne_top_of_le_plane hQ hle), hle⟩

omit hP in
theorem exists_other_point {p : P} (hp : p ∈ (Q : Set P)) : ∃ q ∈ (Q : Set P), q ≠ p := by
  by_contra hne
  push Not at hne
  have hle : Q ≤ pt ℒ p := fun q hq => hne q hq
  have := rank_le_rank hle (by rw [height_pt]; exact ENat.one_ne_top)
  rw [rank_plane hQ, rank_pt] at this
  omega

theorem pt_not_max {p : P} (hp : p ∈ (Q : Set P)) :
    ∃ T, T ≤ Q ∧ pt ℒ p ≤ T ∧ T ≠ pt ℒ p ∧ T ≠ Q := by
  obtain ⟨q, hq, hqp⟩ := exists_other_point hQ hp
  obtain ⟨h2, hle⟩ := rank_pt_sup_pt hP hQ (Ne.symm hqp) hp hq
  refine ⟨_, hle, le_sup_left, fun he => ?_, fun he => ?_⟩
  · rw [he, rank_pt] at h2; omega
  · rw [he, rank_plane hQ] at h2; omega

/-- Two distinct lines in a plane meet in exactly one point. -/
theorem lines_meet_in_plane {S S' : Flat ℒ} (hSQ : S ≤ Q) (hS'Q : S' ≤ Q) (hS2 : rank S = 2)
    (hS'2 : rank S' = 2) (hne : S ≠ S') : ∃ p, S ⊓ S' = pt ℒ p := by
  have := isModularLattice hP
  have hsup : S ⊔ S' = Q := by
    rcases max_of_rank_two hQ hS2 le_sup_left (sup_le hSQ hS'Q) with h | h
    · exfalso
      have hS'S : S' ≤ S := h ▸ le_sup_right
      rcases max_of_rank_two hQ hS'2 hS'S hSQ with h' | h'
      · exact hne h'
      · rw [h', rank_plane hQ] at hS2; omega
    · exact h
  have hf := rankFormula S S' (by rw [hsup]; exact height_ne_top_of_le_plane hQ le_rfl)
  rw [hsup, rank_plane hQ, hS2, hS'2] at hf
  have hfin := height_ne_top_of_le_plane hQ ((inf_le_left : S ⊓ S' ≤ S).trans hSQ)
  apply height_eq_one_iff.1
  rw [← coe_rank hfin, show rank (S ⊓ S') = 1 by omega]; rfl

/-- A plane contains two distinct lines. -/
theorem exists_two_lines_in_plane :
    ∃ S S' : Flat ℒ, S ≤ Q ∧ S' ≤ Q ∧ rank S = 2 ∧ rank S' = 2 ∧ S ≠ S' := by
  have := isModularLattice hP
  have hQne : Q ≠ ⊥ := by
    intro hb; have := rank_plane hQ; rw [hb, rank_bot] at this; omega
  obtain ⟨p, hp⟩ := ne_bot_iff_nonempty.1 hQne
  obtain ⟨q, hq, hqp⟩ := exists_other_point hQ hp
  obtain ⟨h2, hle⟩ := rank_pt_sup_pt hP hQ (Ne.symm hqp) hp hq
  have hlt : pt ℒ p ⊔ pt ℒ q ≠ Q := by intro he; rw [he, rank_plane hQ] at h2; omega
  obtain ⟨r, hr, hrT⟩ : ∃ r ∈ (Q : Set P), r ∉ ((pt ℒ p ⊔ pt ℒ q : Flat ℒ) : Set P) := by
    by_contra hne
    push Not at hne
    exact hlt (le_antisymm hle hne)
  have hpT : p ∈ ((pt ℒ p ⊔ pt ℒ q : Flat ℒ) : Set P) := (le_sup_left : pt ℒ p ≤ _) rfl
  have hrp : p ≠ r := fun e => hrT (e ▸ hpT)
  obtain ⟨h2', hle'⟩ := rank_pt_sup_pt hP hQ hrp hp hr
  refine ⟨_, _, hle, hle', h2, h2', fun he => hrT ?_⟩
  rw [he]; exact (le_sup_right : pt ℒ r ≤ _) rfl

end PlaneFlats

section Faces

variable {N : ℕ} {K : Set (U N)}

/-- **Plane restriction.** Let the flats of a projective space be order isomorphic to the faces of
a compact set `K ⊆ ℝ^N`. For a flat `Q` of rank three, the faces of the face `h Q` form a
projective plane: `PlaneFaces (h Q)`. Its extreme points are the faces `h {p}`, `p ∈ Q`, and its
line faces are the faces `h S` of the lines `S ⊆ Q`. -/
theorem planeRestriction (hP : IsProjectiveSpace ℒ) (hKc : IsCompact K) (h : Flat ℒ ≃o Face K)
    {Q : Flat ℒ} (hQ : height Q = 3) : PlaneFaces (h Q).1 := by
  have := isModularLattice hP
  have hfin : ∀ S, S ≤ Q → height S ≠ ⊤ := fun S hS => height_ne_top_of_le_plane hQ hS
  have hfaces : ∀ G, IsFaceOf (h Q).1 G ↔ ∃ S, S ≤ Q ∧ (h S).1 = G := by
    intro G
    rw [isFaceOf_iff (h Q)]
    constructor
    · rintro ⟨hG, hGQ⟩
      exact ⟨h.symm ⟨G, hG⟩, h.symm_apply_le.2 hGQ, by rw [h.apply_symm_apply]⟩
    · rintro ⟨S, hSQ, rfl⟩
      exact ⟨(h S).2, (coe_le_coe_iff h).2 hSQ⟩
  have hpt : ∀ p, ∃ x ∈ extremePoints ℝ K, (h (pt ℒ p)).1 = {x} :=
    fun p => exists_extreme_of_isAtom h hKc (isAtom_pt p)
  choose ex _ hex using hpt
  have hmem : ∀ p S, ex p ∈ (h S).1 ↔ p ∈ (S : Set P) := by
    intro p S
    rw [← singleton_subset_iff, ← hex p, coe_le_coe_iff h, pt_le_iff]
  have hex_inj : ∀ p q, ex p = ex q ↔ p = q := by
    intro p q
    rw [← singleton_eq_singleton_iff, ← hex p, ← hex q, coe_inj_iff h]
    exact pt_injective.eq_iff
  have hext : ∀ x, x ∈ extremePoints ℝ (h Q).1 ↔ ∃ p ∈ (Q : Set P), ex p = x := by
    intro x
    constructor
    · intro hx
      have hG : IsFaceOf (h Q).1 {x} := ⟨convex_singleton x, isExtreme_singleton.2 hx⟩
      obtain ⟨S, hSQ, hS⟩ := (hfaces _).1 hG
      have hSne : S ≠ ⊥ := by
        rintro rfl; rw [coe_bot_face h] at hS; exact singleton_ne_empty x hS.symm
      obtain ⟨p, hp⟩ := ne_bot_iff_nonempty.1 hSne
      have := (hmem p S).2 hp
      rw [hS] at this
      exact ⟨p, hSQ hp, this⟩
    · rintro ⟨p, hp, rfl⟩
      have hG : IsFaceOf (h Q).1 {ex p} := (hfaces _).2 ⟨pt ℒ p, pt_le_iff.2 hp, hex p⟩
      exact isExtreme_singleton.1 hG.2
  have hS_ne_bot : ∀ S : Flat ℒ, rank S = 2 → S ≠ ⊥ := by
    rintro S hS rfl; rw [rank_bot] at hS; omega
  have hline : ∀ G, IsLineFace (h Q).1 G ↔ ∃ S, S ≤ Q ∧ rank S = 2 ∧ (h S).1 = G := by
    intro G
    constructor
    · rintro ⟨hG, hne, hGQ, hmax⟩
      obtain ⟨S, hSQ, rfl⟩ := (hfaces G).1 hG
      have hS0 : S ≠ ⊥ := by
        intro hb; rw [hb, coe_bot_face h] at hne; exact not_nonempty_empty hne
      have hSQ' : S ≠ Q := fun he => hGQ (by rw [he])
      rcases below_plane_cases hQ hSQ with h0 | ⟨p, rfl⟩ | h2 | h3
      · exact absurd h0 hS0
      · obtain ⟨T, hTQ, hpT, hTp, hTQ'⟩ := pt_not_max hP hQ (hSQ (mem_singleton p))
        rcases hmax (h T).1 ((hfaces _).2 ⟨T, hTQ, rfl⟩) ((coe_le_coe_iff h).2 hpT) with he | he
        · exact absurd ((coe_inj_iff h).1 he) hTp
        · exact absurd ((coe_inj_iff h).1 he) hTQ'
      · exact ⟨S, hSQ, h2, rfl⟩
      · exact absurd h3 hSQ'
    · rintro ⟨S, hSQ, hS2, rfl⟩
      refine ⟨(hfaces _).2 ⟨S, hSQ, rfl⟩, ?_, ?_, ?_⟩
      · rw [nonempty_iff_ne_empty, Ne, coe_eq_empty_iff h]; exact hS_ne_bot S hS2
      · intro he
        have := (coe_inj_iff h).1 he
        rw [this, rank_plane hQ] at hS2; omega
      · intro G' hG' hsub
        obtain ⟨T, hTQ, rfl⟩ := (hfaces _).1 hG'
        rcases max_of_rank_two hQ hS2 ((coe_le_coe_iff h).1 hsub) hTQ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- every nonempty proper face is a point face or a line face
    intro G hG hne hGQ
    obtain ⟨S, hSQ, rfl⟩ := (hfaces G).1 hG
    rcases below_plane_cases hQ hSQ with h0 | ⟨p, rfl⟩ | h2 | h3
    · rw [h0, coe_bot_face h] at hne; exact absurd hne not_nonempty_empty
    · exact Or.inl ⟨hG, ex p, hex p⟩
    · exact Or.inr ((hline _).2 ⟨S, hSQ, h2, rfl⟩)
    · exact absurd (by rw [h3]) hGQ
  · -- two distinct points lie on exactly one line face
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := (hext x).1 hx
    obtain ⟨q, hq, rfl⟩ := (hext y).1 hy
    have hpq : p ≠ q := fun e => hxy (by rw [e])
    obtain ⟨h2, hle⟩ := rank_pt_sup_pt hP hQ hpq hp hq
    have hpS : p ∈ ((pt ℒ p ⊔ pt ℒ q : Flat ℒ) : Set P) := (le_sup_left : pt ℒ p ≤ _) rfl
    have hqS : q ∈ ((pt ℒ p ⊔ pt ℒ q : Flat ℒ) : Set P) := (le_sup_right : pt ℒ q ≤ _) rfl
    refine ⟨(h (pt ℒ p ⊔ pt ℒ q)).1, ⟨(hline _).2 ⟨_, hle, h2, rfl⟩, (hmem p _).2 hpS,
      (hmem q _).2 hqS⟩, ?_⟩
    rintro G ⟨hG, hpG, hqG⟩
    obtain ⟨T, hTQ, hT2, rfl⟩ := (hline G).1 hG
    have hST : pt ℒ p ⊔ pt ℒ q ≤ T :=
      sup_le (pt_le_iff.2 ((hmem p T).1 hpG)) (pt_le_iff.2 ((hmem q T).1 hqG))
    rw [eq_of_le_of_rank_eq hST (hfin T hTQ) (by rw [h2, hT2])]
  · -- two distinct line faces meet in exactly one point
    intro G G' hG hG' hne
    obtain ⟨S, hSQ, hS2, rfl⟩ := (hline G).1 hG
    obtain ⟨S', hS'Q, hS'2, rfl⟩ := (hline G').1 hG'
    have hSS' : S ≠ S' := fun e => hne (by rw [e])
    obtain ⟨p, hp⟩ := lines_meet_in_plane hP hQ hSQ hS'Q hS2 hS'2 hSS'
    have hpSS' : p ∈ (S : Set P) ∩ S' := by rw [← coe_inf, hp]; rfl
    refine ⟨ex p, ⟨(hext _).2 ⟨p, hSQ hpSS'.1, rfl⟩, (hmem p S).2 hpSS'.1,
      (hmem p S').2 hpSS'.2⟩, ?_⟩
    rintro y ⟨hy, hyS, hyS'⟩
    obtain ⟨q, -, rfl⟩ := (hext y).1 hy
    have hq : q ∈ ((S ⊓ S' : Flat ℒ) : Set P) := by
      rw [coe_inf]; exact ⟨(hmem q S).1 hyS, (hmem q S').1 hyS'⟩
    rw [hp] at hq
    rw [mem_singleton_iff.1 hq]
  · -- every line face contains three distinct points
    intro G hG
    obtain ⟨S, hSQ, hS2, rfl⟩ := (hline G).1 hG
    have hS2' : height S = 2 := by rw [← coe_rank (hfin S hSQ), hS2]; rfl
    obtain ⟨L, hL, hSL⟩ := (height_eq_two_iff hP).1 hS2'
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := hP.2.1 L hL
    rw [← hSL] at ha hb hc
    refine ⟨ex a, ex b, ex c, (hext _).2 ⟨a, hSQ ha, rfl⟩, (hext _).2 ⟨b, hSQ hb, rfl⟩,
      (hext _).2 ⟨c, hSQ hc, rfl⟩, (hmem a S).2 ha, (hmem b S).2 hb, (hmem c S).2 hc,
      (hex_inj a b).not.2 hab, (hex_inj a c).not.2 hac, (hex_inj b c).not.2 hbc⟩
  · -- there are two distinct line faces
    obtain ⟨S, S', hSQ, hS'Q, hS2, hS'2, hne⟩ := exists_two_lines_in_plane hP hQ
    exact ⟨(h S).1, (h S').1, (hline _).2 ⟨S, hSQ, hS2, rfl⟩, (hline _).2 ⟨S', hS'Q, hS'2, rfl⟩,
      fun e => hne ((coe_inj_iff h).1 e)⟩

end Faces

end ProjectiveFaces.Incidence
