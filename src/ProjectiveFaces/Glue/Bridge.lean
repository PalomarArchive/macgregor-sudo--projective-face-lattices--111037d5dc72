module

public import ProjectiveFaces.Glue.Rays
public import ProjectiveFaces.PlaneMap

/-!
# The plane face of three frame points as a triangle

For three frame indices `i, j, k`, the face `F_{ijk}` of the plane through the frame points
`p_i, p_j, p_k` is a compact convex set whose faces form a projective plane
(`ProjectiveFaces.Incidence.planeRestriction`), and `e_i, e_j, e_k` is a triangle in it. The vertex
coordinates `a_i, a_j, a_k` of the frame restrict to an exposing family of the three sides, so the
side spaces of the triangle (Section 4) are the side spaces `X_{jk}, X_{ik}, X_{ij}` of the frame
(`planeBridge`). This is the sentence "a triangle already controls the entries on any three
indices" of the proof of Theorem 5.2.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Glue

open Set Module Order
open ProjectiveFacesTargets (U Flat Face Coef Mat coef Idem Allowed)
open ProjectiveFaces.Homogeneous ProjectiveFaces.Incidence ProjectiveFaces.Frame
  ProjectiveFaces.Compression ProjectiveFaces.Minors
open ProjectiveFaces.Projection (spanLift IsExposingFamily)
open ProjectiveFaces.Triangle (IsTriangle side vcoord sideSpace)

set_option linter.unusedSectionVars false

variable {N : ℕ} {K : Set (U N)} {P : Type} {ℒ : Set (Set P)} {r : ℕ} {n : ℕ}
  {hf : Flat ℒ ≃o Face K} {p : Fin n → P} {e : Fin n → U N} {a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)}

theorem face_inf (A B : Flat ℒ) : (hf (A ⊓ B)).1 = (hf A).1 ∩ (hf B).1 := by
  have := coe_inf_face hf (hf A) (hf B)
  simpa using this

/-- An exposing functional of a face `F_B` of `K` restricts to an exposing functional of the face
`F_{A ⊓ B}` of `F_A`. -/
theorem expose_restrict {A B : Flat ℒ} {g : ℝ × U N →ₗ[ℝ] ℝ}
    (hg : IsExposing K (hf B).1 g) :
    (∀ z ∈ liftCone (hf A).1, 0 ≤ g z) ∧
      ∀ z, (z ∈ liftCone (hf A).1 ∧ g z = 0 ↔ z ∈ liftCone (hf (A ⊓ B)).1) := by
  have hAK : liftCone (hf A).1 ≤ liftCone K := liftCone_mono (face_subset hf A)
  refine ⟨fun z hz => hg.1 z (hAK hz), fun z => ⟨fun ⟨hz, h0⟩ => ?_, fun hz => ?_⟩⟩
  · have hzB := (hg.2 z).1 ⟨hAK hz, h0⟩
    rw [face_inf]
    exact mem_liftCone_inter (face_convex hf A) (face_convex hf B) hz hzB
  · have h1 : liftCone (hf (A ⊓ B)).1 ≤ liftCone (hf A).1 :=
      liftCone_mono ((coe_le_coe_iff hf).2 inf_le_left)
    have h2 : liftCone (hf (A ⊓ B)).1 ≤ liftCone (hf B).1 :=
      liftCone_mono ((coe_le_coe_iff hf).2 inf_le_right)
    exact ⟨h1 hz, ((hg.2 z).2 (h2 hz)).2⟩

namespace Ctx

variable (C : Ctx hf r p e a)
include C

/-- A line face of a plane face through two frame vertices is the face of their line. -/
theorem lineFace_eq_edge {Q : Flat ℒ} (hQ : height Q = 3) {G : Set (U N)}
    (hG : IsLineFace (hf Q).1 G) {i j : Fin n} (hij : i ≠ j) (hi : e i ∈ G) (hj : e j ∈ G) :
    G = (hf (edge ℒ p i j)).1 := by
  have := isModularLattice C.hP
  obtain ⟨S, -, hS2, rfl⟩ := lineFace_of_plane hf C.hP hQ hG
  have h1 := (mem_face_iff_le hf (C.hF.vertex i) S).1 hi
  have h2 := (mem_face_iff_le hf (C.hF.vertex j) S).1 hj
  have : edge ℒ p i j = S := eq_of_le_of_rank_eq (sup_le h1 h2) (height_ne_top' C.hd _)
    (by rw [hS2, rank_edge C.hP C.hd C.hF hij])
  rw [this]

/-- **The plane face of three frame points as a triangle**: for distinct `i, j, k`, the frame
vertices form a triangle in the plane face `F_{ijk}` with sides the faces of the three lines, and
some exposing family of that face has vertex coordinates `a_i, a_j, a_k`. -/
theorem planeBridge {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ h' : Set (U N) → (ℝ × U N →ₗ[ℝ] ℝ),
      IsExposingFamily (hf (cflatP ℒ p {i, j, k})).1 h' ∧
      IsTriangle (hf (cflatP ℒ p {i, j, k})).1 ![e i, e j, e k] ∧
      side (hf (cflatP ℒ p {i, j, k})).1 ![e i, e j, e k] 0 = (hf (edge ℒ p j k)).1 ∧
      side (hf (cflatP ℒ p {i, j, k})).1 ![e i, e j, e k] 1 = (hf (edge ℒ p i k)).1 ∧
      side (hf (cflatP ℒ p {i, j, k})).1 ![e i, e j, e k] 2 = (hf (edge ℒ p i j)).1 ∧
      vcoord (hf (cflatP ℒ p {i, j, k})).1 h' ![e i, e j, e k] 0 = a i ∧
      vcoord (hf (cflatP ℒ p {i, j, k})).1 h' ![e i, e j, e k] 1 = a j ∧
      vcoord (hf (cflatP ℒ p {i, j, k})).1 h' ![e i, e j, e k] 2 = a k := by
  classical
  have := isModularLattice C.hP
  set I : Finset (Fin n) := {i, j, k}
  set Q := cflatP ℒ p I
  have hI3 : I.card = 3 := by simp [I, hij, hik, hjk]
  have hQ : height Q = 3 := by
    have := height_eq_of_rank C.hd (rank_cflatP C.hP C.hd C.hF I)
    rw [this, hI3]; rfl
  set Pl := (hf Q).1
  have hPc := face_compact hf C.hKc Q
  have hPv := face_convex hf Q
  have hPP := planeRestriction C.hP C.hKc hf hQ
  set t : Fin 3 → U N := ![e i, e j, e k]
  have hmem : ∀ l ∈ I, p l ∈ (Q : Set P) := fun l hl =>
    pt_le_iff.1 ((pt_le_cflatP_iff C.hF l I).2 hl)
  have hT : IsTriangle Pl t := by
    refine ⟨fun l => ?_, ?_⟩
    · fin_cases l
      · exact extreme_of_le hf (C.hF.vertex i) (hmem i (by simp [I]))
      · exact extreme_of_le hf (C.hF.vertex j) (hmem j (by simp [I]))
      · exact extreme_of_le hf (C.hF.vertex k) (hmem k (by simp [I]))
    · rintro ⟨G, hG, hall⟩
      have hGe := C.lineFace_eq_edge hQ hG hij (hall 0) (hall 1)
      have h2 := hall 2
      rw [hGe] at h2
      have := (vertex_mem_iff C.hF k _).1 h2
      rw [edge_eq_cflatP, pt_le_cflatP_iff C.hF] at this
      simp [Ne.symm hik, Ne.symm hjk] at this
  obtain ⟨hL0, h01, h02, h00⟩ := ProjectiveFaces.Triangle.side_spec hPc hPv hPP hT 0
  obtain ⟨hL1, h11, h12, h10⟩ := ProjectiveFaces.Triangle.side_spec hPc hPv hPP hT 1
  obtain ⟨hL2, h21, h22, h20⟩ := ProjectiveFaces.Triangle.side_spec hPc hPv hPP hT 2
  have hs0 : side Pl t 0 = (hf (edge ℒ p j k)).1 := C.lineFace_eq_edge hQ hL0 hjk h01 h02
  have hs1 : side Pl t 1 = (hf (edge ℒ p i k)).1 := by
    rw [C.lineFace_eq_edge hQ hL1 (Ne.symm hik) h11 h12, edge_comm]
  have hs2 : side Pl t 2 = (hf (edge ℒ p i j)).1 := C.lineFace_eq_edge hQ hL2 hij h21 h22
  have hn01 : side Pl t 0 ≠ side Pl t 1 := fun h => by
    have := h01; rw [h] at this; exact h10 this
  have hn02 : side Pl t 0 ≠ side Pl t 2 := fun h => by
    have := h02; rw [h] at this; exact h20 this
  have hn12 : side Pl t 1 ≠ side Pl t 2 := fun h => by
    have := h11; rw [h] at this; exact h20 this
  obtain ⟨h₀, hh₀⟩ := ProjectiveFaces.Projection.exists_exposingFamily hPv
  let h' : Set (U N) → (ℝ × U N →ₗ[ℝ] ℝ) := fun G =>
    if G = side Pl t 0 then a i else if G = side Pl t 1 then a j
    else if G = side Pl t 2 then a k else h₀ G
  have hv0 : h' (side Pl t 0) = a i := by simp [h']
  have hv1 : h' (side Pl t 1) = a j := by simp [h', Ne.symm hn01]
  have hv2 : h' (side Pl t 2) = a k := by simp [h', Ne.symm hn02, Ne.symm hn12]
  -- the restricted vertex coordinates expose the sides
  have hexp : ∀ (l : Fin n) (S : Flat ℒ), l ∈ I → Q ⊓ oppFlat ℒ p l = S →
      (∀ z ∈ liftCone Pl, 0 ≤ a l z) ∧
        ∀ z, (z ∈ liftCone Pl ∧ a l z = 0 ↔ z ∈ liftCone (hf S).1) := by
    intro l S _ hS
    rw [← hS]
    exact expose_restrict (C.ha l).1
  have hQopp : ∀ l u v : Fin n, I = {l, u, v} → l ≠ u → l ≠ v →
      Q ⊓ oppFlat ℒ p l = edge ℒ p u v := by
    intro l u v hI hlu hlv
    rw [oppFlat, cflatP_inf C.hP C.hd C.hF, edge_eq_cflatP, hI]
    congr 1
    ext m
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨h1 | h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact Or.inl h1
      · exact Or.inr h1
    · rintro (h1 | h1)
      · exact ⟨Or.inr (Or.inl h1), fun h => hlu (h.symm.trans h1)⟩
      · exact ⟨Or.inr (Or.inr h1), fun h => hlv (h.symm.trans h1)⟩
  have e0 := hexp i _ (by simp [I]) (hQopp i j k rfl hij hik)
  have e1 := hexp j _ (by simp [I]) (hQopp j i k (by ext; simp [I]; tauto) (Ne.symm hij) hjk)
  have e2 := hexp k _ (by simp [I]) (hQopp k i j (by ext; simp [I]; tauto) (Ne.symm hik)
    (Ne.symm hjk))
  refine ⟨h', fun G hG => ?_, hT, hs0, hs1, hs2, ?_, ?_, ?_⟩
  · by_cases g0 : G = side Pl t 0
    · subst g0; rw [hv0, hs0]; exact e0
    by_cases g1 : G = side Pl t 1
    · subst g1; rw [hv1, hs1]; exact e1
    by_cases g2 : G = side Pl t 2
    · subst g2; rw [hv2, hs2]; exact e2
    have : h' G = h₀ G := by simp [h', g0, g1, g2]
    rw [this]; exact hh₀ G hG
  · simp only [vcoord, hv0]
    rw [show t 0 = e i from rfl, (C.ha i).2, inv_one, one_smul]
  · simp only [vcoord, hv1]
    rw [show t 1 = e j from rfl, (C.ha j).2, inv_one, one_smul]
  · simp only [vcoord, hv2]
    rw [show t 2 = e k from rfl, (C.ha k).2, inv_one, one_smul]

end Ctx

end ProjectiveFaces.Glue
