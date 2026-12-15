module

public import ProjectiveFaces.Frame.Unique

/-!
# Plane faces inside a projective space of faces

Setting of Section 5: the faces of a compact convex set `K` form the flats of a projective space of
dimension `r ≥ 2` (order isomorphism `hf`).

* `lineFace_of_plane`: the line faces of a plane face are the faces of the lines in the plane.
* `lineDim_eq`, `exists_lineDim`: all line faces have the same dimension `d + 1`, `d ≥ 1` (meeting
  lines lie in a plane face, Theorem 2.4 there; two disjoint lines both meet a third line).
* `sep_line`: **the hyperplanes through a line point and a fixed complement separate the lifted
  span of the line.** Let `S` be a line and `C` a flat with `S ⊓ C = ⊥`, `S ⊔ C = ⊤`. A vector of
  the lifted span `E_S` killed by every exposing functional of every hyperplane face
  `s ⊔ C`, `s ∈ S`, is zero. This is the step "their half-spaces cut out `C_L` in `E_L` by the
  segment argument of Proposition 3.2, and by pointedness their restrictions span `E_L^*`" of the
  proof of Theorem 5.2.
-/

@[expose] public section

namespace ProjectiveFaces.Frame

open Set Module Order
open ProjectiveFacesTargets
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence
open ProjectiveFaces.Projection (spanLift IsExposingFamily)

variable {N : ℕ} {K : Set (U N)} {P : Type} {ℒ : Set (Set P)} {r : ℕ}

/-- The cone over an intersection of two convex sets is the intersection of the cones. -/
theorem mem_liftCone_inter {A B : Set (U N)} (hA : Convex ℝ A) (hB : Convex ℝ B) {z : ℝ × U N}
    (hzA : z ∈ liftCone A) (hzB : z ∈ liftCone B) : z ∈ liftCone (A ∩ B) := by
  rcases (mem_liftCone hA).1 hzA with rfl | ⟨t, ht, x, hx, rfl⟩
  · exact zero_mem _
  rcases (mem_liftCone hB).1 hzB with h0 | ⟨t', ht', y, hy, he⟩
  · exfalso
    have := congrArg Prod.fst h0
    simp [liftPt] at this; exact ht.ne' this
  · have h1 : t = t' := by simpa [liftPt] using congrArg Prod.fst he
    subst h1
    have h2 : x = y := by
      have := congrArg Prod.snd he
      simp only [liftPt, Prod.smul_mk, smul_eq_mul] at this
      exact smul_right_injective _ ht.ne' this
    subst h2
    exact smul_liftPt_mem ht.le ⟨hx, hy⟩

variable (hf : Flat ℒ ≃o Face K)

/-- The line faces of a plane face are the faces of the lines in the plane. -/
theorem lineFace_of_plane (hP : IsProjectiveSpace ℒ) {Q : Flat ℒ} (hQ : height Q = 3)
    {G : Set (U N)} (hG : IsLineFace (hf Q).1 G) : ∃ S, S ≤ Q ∧ rank S = 2 ∧ (hf S).1 = G := by
  obtain ⟨⟨hGf, hGQ⟩, hne, hGQ', hmax⟩ := hG
  obtain ⟨hGK, hGsub⟩ := (isFaceOf_iff (hf Q)).1 ⟨hGf, hGQ⟩
  set S := hf.symm ⟨G, hGK⟩
  have hS : (hf S).1 = G := by simp [S]
  have hSQ : S ≤ Q := by rw [← coe_le_coe_iff hf, hS]; exact hGsub
  have hS0 : S ≠ ⊥ := by
    intro hb; rw [← hS, hb, coe_bot_face hf] at hne; exact not_nonempty_empty hne
  have hSQ' : S ≠ Q := fun he => hGQ' (by rw [← hS, he])
  refine ⟨S, hSQ, ?_, hS⟩
  rcases below_plane_cases hQ hSQ with h0 | ⟨p, hp⟩ | h2 | h3
  · exact absurd h0 hS0
  · have hpS : p ∈ (S : Set P) := by rw [hp, coe_pt]; exact mem_singleton p
    obtain ⟨T, hTQ, hpT, hTp, hTQ'⟩ := pt_not_max hP hQ (hSQ hpS)
    have hface : IsFaceOf (hf Q).1 (hf T).1 :=
      (isFaceOf_iff (hf Q)).2 ⟨(hf T).2, (coe_le_coe_iff hf).2 hTQ⟩
    have hsub : G ⊆ (hf T).1 := by rw [← hS, hp]; exact (coe_le_coe_iff hf).2 hpT
    rcases hmax (hf T).1 hface hsub with he | he
    · exact absurd ((coe_inj_iff hf).1 (by rw [he, ← hS, hp])) hTp
    · exact absurd ((coe_inj_iff hf).1 he) hTQ'
  · exact h2
  · exact absurd h3 hSQ'

/-- Two meeting lines have line faces of the same dimension. -/
theorem lineDim_eq_of_meet (hP : IsProjectiveSpace ℒ) (hKc : IsCompact K) (hd : HasProjDim ℒ r)
    {S S' : Flat ℒ} (hS : rank S = 2) (hS' : rank S' = 2) (hm : S ⊓ S' ≠ ⊥) :
    finrank ℝ (vectorSpan ℝ (hf S).1) = finrank ℝ (vectorSpan ℝ (hf S').1) := by
  have := isModularLattice hP
  by_cases he : S = S'
  · rw [he]
  have hlt : S ⊓ S' < S := by
    refine lt_of_le_of_ne inf_le_left fun h => he ?_
    have hle : S ≤ S' := h ▸ inf_le_right
    exact eq_of_le_of_rank_eq hle (height_ne_top' hd _) (by rw [hS, hS'])
  have h1 := rank_lt_rank hlt (height_ne_top' hd _)
  have h0 : rank (S ⊓ S') ≠ 0 := fun h => hm ((rank_eq_zero_iff (height_ne_top' hd _)).1 h)
  have hf' := rankFormula S S' (height_ne_top' hd _)
  have hQ : height (S ⊔ S') = 3 := height_eq_of_rank (k := 3) hd (by omega)
  obtain ⟨d, -, hdim⟩ := ProjectiveFaces.PlaneTopology.commonLineDim (face_compact hf hKc _)
    (face_convex hf _) (planeRestriction hP hKc hf hQ)
  rw [hdim _ (isLineFace_of_le hf hQ le_sup_left hS),
    hdim _ (isLineFace_of_le hf hQ le_sup_right hS')]

/-- **All line faces have the same dimension.** -/
theorem lineDim_eq (hP : IsProjectiveSpace ℒ) (hKc : IsCompact K) (hd : HasProjDim ℒ r)
    {S S' : Flat ℒ} (hS : rank S = 2) (hS' : rank S' = 2) :
    finrank ℝ (vectorSpan ℝ (hf S).1) = finrank ℝ (vectorSpan ℝ (hf S').1) := by
  have := isModularLattice hP
  have hne : ∀ T : Flat ℒ, rank T = 2 → T ≠ ⊥ := by
    rintro T hT rfl; rw [ProjectiveFaces.Incidence.rank_bot] at hT; omega
  obtain ⟨a, ha⟩ := ne_bot_iff_nonempty.1 (hne S hS)
  obtain ⟨b, hb⟩ := ne_bot_iff_nonempty.1 (hne S' hS')
  by_cases hab : a = b
  · subst hab
    refine lineDim_eq_of_meet hf hP hKc hd hS hS' fun h => ?_
    have : pt ℒ a ≤ S ⊓ S' := le_inf (pt_le_iff.2 ha) (pt_le_iff.2 hb)
    rw [h] at this; exact (isAtom_pt a).1 (le_bot_iff.1 this)
  set T := pt ℒ a ⊔ pt ℒ b
  have hT : rank T = 2 := rank_atom_sup_atom (isAtom_pt a) (isAtom_pt b)
    (fun e => hab (pt_injective e)) (height_ne_top' hd _)
  have m1 : S ⊓ T ≠ ⊥ := fun h => by
    have : pt ℒ a ≤ S ⊓ T := le_inf (pt_le_iff.2 ha) le_sup_left
    rw [h] at this; exact (isAtom_pt a).1 (le_bot_iff.1 this)
  have m2 : T ⊓ S' ≠ ⊥ := fun h => by
    have : pt ℒ b ≤ T ⊓ S' := le_inf le_sup_right (pt_le_iff.2 hb)
    rw [h] at this; exact (isAtom_pt b).1 (le_bot_iff.1 this)
  rw [lineDim_eq_of_meet hf hP hKc hd hS hT m1, lineDim_eq_of_meet hf hP hKc hd hT hS' m2]

/-- The common dimension of the line faces: every line face has dimension `d + 1` with `d ≥ 1`,
and lifted span of dimension `d + 2`. -/
theorem exists_lineDim (hP : IsProjectiveSpace ℒ) (hKc : IsCompact K) (hd : HasProjDim ℒ r)
    (hr : 2 ≤ r) (S₀ : Flat ℒ) (hS₀ : rank S₀ = 2) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ S : Flat ℒ, rank S = 2 →
      finrank ℝ (vectorSpan ℝ (hf S).1) = d + 1 ∧ finrank ℝ (spanLift (hf S).1) = d + 2 := by
  obtain ⟨Q, hSQ, hQ⟩ := exists_plane_above hP hd hr hS₀
  obtain ⟨d, hd1, hdim⟩ := ProjectiveFaces.PlaneTopology.commonLineDim (face_compact hf hKc _)
    (face_convex hf _) (planeRestriction hP hKc hf hQ)
  have h0 := hdim _ (isLineFace_of_le hf hQ hSQ hS₀)
  refine ⟨d, hd1, fun S hS => ?_⟩
  have h1 : finrank ℝ (vectorSpan ℝ (hf S).1) = d + 1 := by rw [lineDim_eq hf hP hKc hd hS hS₀, h0]
  refine ⟨h1, ?_⟩
  have hne : (hf S).1.Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, coe_eq_empty_iff hf]
    rintro rfl; rw [ProjectiveFaces.Incidence.rank_bot] at hS; omega
  rw [lift_span hne, h1]

/-- **Separation on a line.** Let `S` be a line and `C` a flat with `S ⊓ C = ⊥` and `S ⊔ C = ⊤`
(so each `s ⊔ C`, `s ∈ S`, is a hyperplane). A vector of the lifted span of the line face of `S`
on which every exposing functional of every hyperplane face `s ⊔ C`, `s ∈ S`, vanishes is zero. -/
theorem sep_line (hP : IsProjectiveSpace ℒ) (hKc : IsCompact K) (hcv : Convex ℝ K)
    (hd : HasProjDim ℒ r) (hr : 2 ≤ r) {S C : Flat ℒ} (hS : rank S = 2) (hSC : S ⊓ C = ⊥)
    (hSC' : S ⊔ C = ⊤) {z : ℝ × U N} (hz : z ∈ spanLift (hf S).1)
    (hker : ∀ s ∈ (S : Set P), ∀ g, IsExposing K (hf (pt ℒ s ⊔ C)).1 g → g z = 0) : z = 0 := by
  have := isModularLattice hP
  have hrk := rankFormula S C (height_ne_top' hd _)
  rw [hSC', hSC, rank_top hd, ProjectiveFaces.Incidence.rank_bot, hS] at hrk
  -- a point `b` of `C` and the plane `Q = S ⊔ b`
  have hC0 : C ≠ ⊥ := by
    rintro rfl; rw [ProjectiveFaces.Incidence.rank_bot] at hrk; omega
  obtain ⟨b, hb⟩ := ne_bot_iff_nonempty.1 hC0
  have hbS : ¬ pt ℒ b ≤ S := fun h => by
    have : pt ℒ b ≤ S ⊓ C := le_inf h (pt_le_iff.2 hb)
    rw [hSC] at this; exact (isAtom_pt b).1 (le_bot_iff.1 this)
  set Q := S ⊔ pt ℒ b
  have hQ : height Q = 3 :=
    height_eq_of_rank hd (by rw [rank_sup_atom (isAtom_pt b) hbS (height_ne_top' hd _), hS])
  obtain ⟨eb, heb⟩ := exists_vertex hf hKc b
  set Pl := (hf Q).1
  have hPc := face_compact hf hKc Q
  have hPv := face_convex hf Q
  have hPP := planeRestriction hP hKc hf hQ
  have hebP : eb ∈ Pl.extremePoints ℝ := extreme_of_le hf heb (show b ∈ (Q : Set P) from
    pt_le_iff.1 le_sup_right)
  have hB := isLineFace_of_le hf hQ (le_sup_left : S ≤ Q) hS
  have hebS : eb ∉ (hf S).1 := fun h => hbS ((mem_face_iff_le hf heb S).1 h)
  -- for each point `s ∈ S`, `s ⊔ C` is a hyperplane
  have hHs : ∀ s ∈ (S : Set P), IsCoatom (pt ℒ s ⊔ C) ∧ pt ℒ s ⊔ C ≠ ⊥ := by
    intro s hs
    have hsC : ¬ pt ℒ s ≤ C := fun h => by
      have : pt ℒ s ≤ S ⊓ C := le_inf (pt_le_iff.2 hs) h
      rw [hSC] at this; exact (isAtom_pt s).1 (le_bot_iff.1 this)
    have h1 := rank_sup_atom (isAtom_pt s) hsC (height_ne_top' hd _)
    refine ⟨isCoatom_of_rank hP hd (by rw [sup_comm, h1]; omega), fun h => ?_⟩
    have : pt ℒ s ≤ ⊥ := h ▸ le_sup_left
    exact (isAtom_pt s).1 (le_bot_iff.1 this)
  -- an exposing family of the plane face whose members through `eb` expose hyperplanes `s ⊔ C`
  obtain ⟨hdef, hhdef⟩ := ProjectiveFaces.Projection.exists_exposingFamily hPv
  have key : ∀ G : Set (U N), ∃ g : ℝ × U N →ₗ[ℝ] ℝ, IsLineFace Pl G →
      ((∀ w ∈ liftCone Pl, 0 ≤ g w) ∧ ∀ w, (w ∈ liftCone Pl ∧ g w = 0 ↔ w ∈ liftCone G)) ∧
      (eb ∈ G → ∃ s ∈ (S : Set P), IsExposing K (hf (pt ℒ s ⊔ C)).1 g) := by
    intro G
    by_cases hG : IsLineFace Pl G ∧ eb ∈ G
    · obtain ⟨hGl, hebG⟩ := hG
      obtain ⟨SG, hSGQ, hSG2, hSGe⟩ := lineFace_of_plane hf hP hQ hGl
      have hbSG : pt ℒ b ≤ SG := (mem_face_iff_le hf heb SG).1 (hSGe ▸ hebG)
      have hne : SG ≠ S := fun e => hbS (e ▸ hbSG)
      obtain ⟨s, hs⟩ := lines_meet_in_plane hP hQ hSGQ le_sup_left hSG2 hS hne
      have hsS : s ∈ (S : Set P) := pt_le_iff.1 (hs ▸ inf_le_right)
      have hsSG : pt ℒ s ≤ SG := hs ▸ inf_le_left
      obtain ⟨hcoat, hne0⟩ := hHs s hsS
      obtain ⟨g, hg⟩ := exists_isExposing hcv hf hcoat hne0
      set H := pt ℒ s ⊔ C
      -- `SG = b ⊔ s ≤ H`
      have hbs : b ≠ s := fun e => hbS (e ▸ pt_le_iff.2 hsS)
      have hbs2 : rank (pt ℒ b ⊔ pt ℒ s) = 2 := rank_atom_sup_atom (isAtom_pt b) (isAtom_pt s)
        (fun e => hbs (pt_injective e)) (height_ne_top' hd _)
      have hSGeq : pt ℒ b ⊔ pt ℒ s = SG :=
        eq_of_le_of_rank_eq (sup_le hbSG hsSG) (height_ne_top' hd _) (by rw [hSG2, hbs2])
      have hSGH : SG ≤ H := hSGeq ▸ sup_le ((pt_le_iff.2 hb).trans le_sup_right) le_sup_left
      have hQH : ¬ Q ≤ H := fun h => hcoat.1 (by
        apply top_le_iff.1; rw [← hSC']
        exact sup_le ((le_sup_left : S ≤ Q).trans h) le_sup_right)
      have hQinf : Q ⊓ H = SG := by
        rcases max_of_rank_two hQ hSG2 (le_inf hSGQ hSGH) inf_le_left with h | h
        · exact h
        · exact absurd (h ▸ inf_le_right) hQH
      have hinter : Pl ∩ (hf H).1 = G := by
        rw [← hSGe, ← hQinf]
        have := coe_inf_face hf (hf Q) (hf H)
        simpa using this.symm
      refine ⟨g, fun _ => ⟨⟨fun w hw => hg.1 w (liftCone_mono (face_subset hf Q) hw),
        fun w => ⟨fun ⟨hw, h0⟩ => ?_, fun hw => ?_⟩⟩, fun _ => ⟨s, hsS, hg⟩⟩⟩
      · have hwH : w ∈ liftCone (hf H).1 :=
          (hg.2 w).1 ⟨liftCone_mono (face_subset hf Q) hw, h0⟩
        have := mem_liftCone_inter hPv (face_convex hf H) hw hwH
        rwa [hinter] at this
      · have hGP : G ⊆ Pl := hGl.1.2.subset
        have hGH : G ⊆ (hf H).1 := hSGe ▸ (coe_le_coe_iff hf).2 hSGH
        exact ⟨liftCone_mono hGP hw, ((hg.2 w).2 (liftCone_mono hGH hw)).2⟩
    · refine ⟨hdef G, fun hGl => ⟨hhdef G hGl, fun hebG => absurd ⟨hGl, hebG⟩ hG⟩⟩
  choose hPl hhPl using key
  have hfam : IsExposingFamily Pl hPl := fun G hG => (hhPl G hG).1
  have hzero : ∀ G, IsLineFace Pl G → eb ∈ G → hPl G z = 0 := by
    intro G hG hebG
    obtain ⟨s, hs, hg⟩ := (hhPl G hG).2 hebG
    exact hker s hs _ hg
  have h1 := ProjectiveFaces.Projection.cutOut hPc hPv hPP hfam hebP hB hebS hz
    (fun G hG hebG => (hzero G hG hebG).ge)
  have h2 := ProjectiveFaces.Projection.cutOut hPc hPv hPP hfam hebP hB hebS (neg_mem hz)
    (fun G hG hebG => by rw [map_neg, hzero G hG hebG, neg_zero])
  exact liftCone_salient (face_convex hf S) h1 h2

end ProjectiveFaces.Frame
