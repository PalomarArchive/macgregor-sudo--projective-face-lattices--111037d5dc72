module

public import ProjectiveFaces.Frame.Coords

/-!
# Spanning: every coordinate face is spanned by its vertices and side spaces

For a frame with vertex coordinates, the lifted span of each coordinate face `F_I` is assembled
from the vertices `e_i`, `i ∈ I`, and the side spaces `X_{ij}`, `i, j ∈ I` (`spanLift_le_suppImage`).
The proof is the induction of the paper (cf. De Schepper, Krauss, Schillewaert and Van Maldeghem,
*On local Veronesean caps*, proof of Proposition 4.6): an extreme point of `F_I` off the line of
two vertices `e_{i₁}, e_{i₂}` lies in a plane face through them and a point `y` of the coordinate
face of the other vertices; the triangle `e_{i₁}, e_{i₂}, y` spans that plane face by Lemma 4.1,
and each of its sides lies in a smaller coordinate face.
-/

@[expose] public section

namespace ProjectiveFaces.Frame

open Set Module Order
open ProjectiveFacesTargets
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence
open ProjectiveFaces.Projection (spanLift)

variable {N : ℕ} {K : Set (U N)} {P : Type} {ℒ : Set (Set P)} {r : ℕ} {n : ℕ}

/-- Coordinates supported on `I`: vertex coordinates outside `I` and side coordinates of pairs not
inside `I` vanish. -/
def supp (hf : Flat ℒ ≃o Face K) (p : Fin n → P) (a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ))
    (I : Finset (Fin n)) : Submodule ℝ (FrameDom hf p a) where
  carrier := {v | (∀ i, i ∉ I → v.1 i = 0) ∧ ∀ q : Pair n, ¬ (q.1.1 ∈ I ∧ q.1.2 ∈ I) → v.2 q = 0}
  add_mem' := by
    rintro v w ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun i hi => by simp [h1 i hi, h3 i hi], fun q hq => by simp [h2 q hq, h4 q hq]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c v ⟨h1, h2⟩
    exact ⟨fun i hi => by simp [h1 i hi], fun q hq => by simp [h2 q hq]⟩

theorem mem_supp {hf : Flat ℒ ≃o Face K} {p : Fin n → P} {a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)}
    {I : Finset (Fin n)} {v : FrameDom hf p a} :
    v ∈ supp hf p a I ↔
      (∀ i, i ∉ I → v.1 i = 0) ∧ ∀ q : Pair n, ¬ (q.1.1 ∈ I ∧ q.1.2 ∈ I) → v.2 q = 0 :=
  Iff.rfl

theorem supp_mono {hf : Flat ℒ ≃o Face K} {p : Fin n → P} {a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)}
    {I J : Finset (Fin n)} (h : I ⊆ J) : supp hf p a I ≤ supp hf p a J := by
  rintro v ⟨h1, h2⟩
  exact ⟨fun i hi => h1 i fun hI => hi (h hI),
    fun q hq => h2 q fun hI => hq ⟨h hI.1, h hI.2⟩⟩

/-- The vectors assembled from coordinates supported on `I`. -/
noncomputable def suppImage (hf : Flat ℒ ≃o Face K) (p : Fin n → P) (e : Fin n → U N)
    (a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)) (I : Finset (Fin n)) : Submodule ℝ (ℝ × U N) :=
  (supp hf p a I).map (assemble hf p e a)

section Gen

variable {hf : Flat ℒ ≃o Face K} {p : Fin n → P} {e : Fin n → U N}
  {a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)}

theorem suppImage_mono {I J : Finset (Fin n)} (h : I ⊆ J) :
    suppImage hf p e a I ≤ suppImage hf p e a J :=
  Submodule.map_mono (supp_mono h)

theorem vertex_mem_suppImage {I : Finset (Fin n)} {i : Fin n} (hi : i ∈ I) :
    liftPt (e i) ∈ suppImage hf p e a I := by
  refine ⟨(Pi.single i 1, 0), ⟨fun m hm => ?_, fun q _ => rfl⟩, ?_⟩
  · have : m ≠ i := fun h => hm (h ▸ hi)
    simp [this]
  · rw [assemble_apply]
    simp [Pi.single_apply]

theorem side_le_suppImage {I : Finset (Fin n)} {i j : Fin n} (hi : i ∈ I) (hj : j ∈ I)
    (hij : i < j) : sideSp hf p a i j ≤ suppImage hf p e a I := by
  intro x hx
  set q₀ : Pair n := ⟨(i, j), hij⟩
  refine ⟨(0, Pi.single q₀ ⟨x, hx⟩), ⟨fun _ _ => rfl, fun q hq => ?_⟩, ?_⟩
  · have : q ≠ q₀ := fun h => hq (h ▸ ⟨hi, hj⟩)
    simp [this]
  · rw [assemble_apply]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single q₀]
    · simp
    · intro q _ hq; simp [hq]
    · simp

theorem side_le_suppImage' {I : Finset (Fin n)} {i j : Fin n} (hi : i ∈ I) (hj : j ∈ I)
    (hij : i ≠ j) : sideSp hf p a i j ≤ suppImage hf p e a I := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact side_le_suppImage hi hj h
  · rw [← sideSp_symm]; exact side_le_suppImage hj hi h

variable (hF : IsFrame hf p e) (ha : IsVertexCoords hf p e a)
include hF ha

/-- The lifted span of a line `L_{ij}` is `ℝ e_i + ℝ e_j + X_{ij}`. -/
theorem edge_le_suppImage {I : Finset (Fin n)} {i j : Fin n} (hi : i ∈ I) (hj : j ∈ I)
    (hij : i ≠ j) : spanLift (hf (edge ℒ p i j)).1 ≤ suppImage hf p e a I := by
  intro z hz
  set w := z - a i z • liftPt (e i) - a j z • liftPt (e j)
  have hw : w ∈ sideSp hf p a i j := by
    refine ⟨⟨Submodule.sub_mem _ (Submodule.sub_mem _ hz
      (Submodule.smul_mem _ _ (vertex_mem_edge_left hF i j)))
      (Submodule.smul_mem _ _ (vertex_mem_edge_right hF i j)), ?_⟩, ?_⟩
    · show a i w = 0
      simp only [w, map_sub, map_smul, smul_eq_mul, a_vertex hF ha]
      simp [Ne.symm hij]
    · show a j w = 0
      simp only [w, map_sub, map_smul, smul_eq_mul, a_vertex hF ha]
      simp [hij]
  have : z = a i z • liftPt (e i) + a j z • liftPt (e j) + w := by simp only [w]; abel
  rw [this]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (vertex_mem_suppImage hi))
    (Submodule.smul_mem _ _ (vertex_mem_suppImage hj))) (side_le_suppImage' hi hj hij hw)

end Gen

/-- A line face of a plane face through two extreme points whose points lie in a flat `A` lies
in the face of `A`. -/
theorem lineFace_sub {hf : Flat ℒ ≃o Face K} (hP : IsProjectiveSpace ℒ) {r : ℕ}
    (hd : HasProjDim ℒ r) {Q : Flat ℒ} (hQ : height Q = 3) {G : Set (U N)}
    (hG : IsLineFace (hf Q).1 G) {b₁ b₂ : P} (hb : b₁ ≠ b₂) {u₁ u₂ : U N}
    (hu₁ : (hf (pt ℒ b₁)).1 = {u₁}) (hu₂ : (hf (pt ℒ b₂)).1 = {u₂}) (h₁ : u₁ ∈ G) (h₂ : u₂ ∈ G)
    {A : Flat ℒ} (hA₁ : pt ℒ b₁ ≤ A) (hA₂ : pt ℒ b₂ ≤ A) : G ⊆ (hf A).1 := by
  have := isModularLattice hP
  obtain ⟨S, -, hS2, rfl⟩ := lineFace_of_plane hf hP hQ hG
  have h1 := (mem_face_iff_le hf hu₁ S).1 h₁
  have h2 := (mem_face_iff_le hf hu₂ S).1 h₂
  have hr2 := rank_atom_sup_atom (isAtom_pt b₁) (isAtom_pt b₂) (fun e => hb (pt_injective e))
    (height_ne_top' hd (pt ℒ b₁ ⊔ pt ℒ b₂))
  have hSeq : pt ℒ b₁ ⊔ pt ℒ b₂ = S :=
    eq_of_le_of_rank_eq (sup_le h1 h2) (height_ne_top' hd _) (by rw [hS2, hr2])
  exact (coe_le_coe_iff hf).2 (hSeq ▸ sup_le hA₁ hA₂)

section Main

variable (hP : IsProjectiveSpace ℒ) (hKc : IsCompact K) (hcv : Convex ℝ K) (hd : HasProjDim ℒ r)
  (hr : 2 ≤ r) {hf : Flat ℒ ≃o Face K} (hn : n = r + 1) {p : Fin n → P} {e : Fin n → U N}
  (hF : IsFrame hf p e) {a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)} (ha : IsVertexCoords hf p e a)
include hP hKc hd hF ha

/-- **Spanning.** The lifted span of the coordinate face `F_I` is assembled from the vertices and
side spaces indexed in `I`. -/
theorem spanLift_le_suppImage (I : Finset (Fin n)) :
    spanLift (hf (cflatP ℒ p I)).1 ≤ suppImage hf p e a I := by
  have := isModularLattice hP
  induction hI : I.card using Nat.strong_induction_on generalizing I with
  | _ k ih =>
  subst hI
  rcases Nat.lt_or_ge I.card 2 with hlt | hge
  · -- at most one vertex
    rcases (show I.card = 0 ∨ I.card = 1 by omega) with h0 | h1
    · rw [Finset.card_eq_zero.1 h0]
      simp [cflatP, coe_bot_face hf, spanLift]
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
      have : (hf (cflatP ℒ p {i})).1 = {e i} := by
        rw [cflatP, cflat_singleton]; exact hF.vertex i
      rw [this, show spanLift ({e i} : Set (U N)) = Submodule.span ℝ {liftPt (e i)} by
        simp [spanLift, image_singleton]]
      rw [Submodule.span_le, singleton_subset_iff]
      exact vertex_mem_suppImage (Finset.mem_singleton_self i)
  -- two vertices `i₁ ≠ i₂` in `I`
  obtain ⟨i₁, hi₁, i₂, hi₂, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < I.card)
  set FI := cflatP ℒ p I
  refine (spanLift_le_ext (face_compact hf hKc FI) (face_convex hf FI)).trans ?_
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  have hxK : x ∈ K.extremePoints ℝ :=
    isExtreme_singleton.1 ((hf FI).2.2.trans (isExtreme_singleton.2 hx))
  obtain ⟨A₀, hA₀, hxA⟩ := exists_isAtom_of_extreme hf hKc hxK
  obtain ⟨ax, rfl⟩ := isAtom_iff.1 hA₀
  have haxI : pt ℒ ax ≤ FI := (mem_face_iff_le hf hxA FI).1 hx.1
  set L := edge ℒ p i₁ i₂
  have hLc : L = cflatP ℒ p {i₁, i₂} := edge_eq_cflatP p i₁ i₂
  by_cases hxL : pt ℒ ax ≤ L
  · exact edge_le_suppImage hF ha hi₁ hi₂ h12
      (Submodule.subset_span (mem_image_of_mem _ ((mem_face_iff_le hf hxA L).2 hxL)))
  -- the plane `Q = L ⊔ x` and the point `y` of `F_J`, `J = I ∖ {i₁, i₂}`
  set J := (I.erase i₁).erase i₂
  have hi₂' : i₂ ∈ I.erase i₁ := Finset.mem_erase.2 ⟨Ne.symm h12, hi₂⟩
  have hJcard : J.card + 2 = I.card := by
    rw [Finset.card_erase_of_mem hi₂', Finset.card_erase_of_mem hi₁]; omega
  have hLI : L ≤ FI := by
    rw [hLc, cflatP_le_iff hF]; intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl <;> assumption
  have hJI : cflatP ℒ p J ≤ FI :=
    (cflatP_le_iff hF).2 ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  set Q := L ⊔ pt ℒ ax
  have hQ3 : rank Q = 3 := by
    rw [rank_sup_atom (isAtom_pt ax) hxL (height_ne_top' hd _), rank_edge hP hd hF h12]
  have hQ : height Q = 3 := height_eq_of_rank hd hQ3
  have hQJ : Q ⊔ cflatP ℒ p J = FI := by
    refine le_antisymm (sup_le (sup_le hLI haxI) hJI) ?_
    calc FI ≤ L ⊔ cflatP ℒ p J := by
          rw [hLc, cflatP, cflatP, ← cflat_union]
          refine cflat_mono fun m hm => ?_
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, J,
            Finset.mem_erase]
          by_cases h1 : m = i₁
          · exact Or.inl (Or.inl h1)
          by_cases h2 : m = i₂
          · exact Or.inl (Or.inr h2)
          exact Or.inr ⟨h2, h1, hm⟩
      _ ≤ Q ⊔ cflatP ℒ p J := sup_le_sup_right le_sup_left _
  have hrk := rankFormula Q (cflatP ℒ p J) (height_ne_top' hd _)
  rw [hQJ, rank_cflatP hP hd hF, rank_cflatP hP hd hF, hQ3] at hrk
  obtain ⟨yb, hyb⟩ := exists_pt_of_rank_one hd (show rank (Q ⊓ cflatP ℒ p J) = 1 by omega)
  obtain ⟨y, hy⟩ := exists_vertex hf hKc yb
  have hybQ : pt ℒ yb ≤ Q := hyb ▸ inf_le_left
  have hybJ : pt ℒ yb ≤ cflatP ℒ p J := hyb ▸ inf_le_right
  have hybL : ¬ pt ℒ yb ≤ L := fun h => by
    have : pt ℒ yb ≤ L ⊓ cflatP ℒ p J := le_inf h hybJ
    rw [hLc, cflatP_inf hP hd hF] at this
    have hempty : ({i₁, i₂} : Finset (Fin n)) ∩ J = ∅ := by
      ext m; simp [J]
    rw [hempty, cflatP, cflat_empty] at this
    exact (isAtom_pt yb).1 (le_bot_iff.1 this)
  have hne₁ : p i₁ ≠ yb := fun h => hybL (h ▸ le_sup_left)
  have hne₂ : p i₂ ≠ yb := fun h => hybL (h ▸ le_sup_right)
  have hne₁₂ : p i₁ ≠ p i₂ := fun h => h12 (frame_injective hF h)
  -- the triangle in the plane face
  set Pl := (hf Q).1
  have hPc := face_compact hf hKc Q
  have hPv := face_convex hf Q
  have hPP := planeRestriction hP hKc hf hQ
  obtain ⟨hPl, hhPl⟩ := ProjectiveFaces.Projection.exists_exposingFamily hPv
  set t : Fin 3 → U N := ![e i₁, e i₂, y]
  have hpi₁Q : p i₁ ∈ (Q : Set P) := pt_le_iff.1 ((le_sup_left : pt ℒ (p i₁) ≤ L).trans le_sup_left)
  have hpi₂Q : p i₂ ∈ (Q : Set P) :=
    pt_le_iff.1 ((le_sup_right : pt ℒ (p i₂) ≤ L).trans le_sup_left)
  have hT : ProjectiveFaces.Triangle.IsTriangle Pl t := by
    refine ⟨fun k => ?_, ?_⟩
    · fin_cases k
      · exact extreme_of_le hf (hF.vertex i₁) hpi₁Q
      · exact extreme_of_le hf (hF.vertex i₂) hpi₂Q
      · exact extreme_of_le hf hy (pt_le_iff.1 hybQ)
    · rintro ⟨G, hG, hall⟩
      obtain ⟨SG, -, hSG2, rfl⟩ := lineFace_of_plane hf hP hQ hG
      have h0 : pt ℒ (p i₁) ≤ SG := (mem_face_iff_le hf (hF.vertex i₁) SG).1 (hall 0)
      have h1 : pt ℒ (p i₂) ≤ SG := (mem_face_iff_le hf (hF.vertex i₂) SG).1 (hall 1)
      have h2 : pt ℒ yb ≤ SG := (mem_face_iff_le hf hy SG).1 (hall 2)
      have hLS : L = SG := eq_of_le_of_rank_eq (sup_le h0 h1) (height_ne_top' hd _)
        (by rw [hSG2, rank_edge hP hd hF h12])
      exact hybL (hLS ▸ h2)
  have hxPl : liftPt x ∈ spanLift Pl :=
    Submodule.subset_span (mem_image_of_mem _ ((mem_face_iff_le hf hxA Q).2 le_sup_right))
  obtain ⟨c, s, hs, hxe⟩ := ProjectiveFaces.Triangle.exists_decomp hPc hPv hPP hhPl hT hxPl
  rw [hxe]
  -- the vertices
  have hJlt : J.card < I.card := by omega
  have hyT : liftPt y ∈ suppImage hf p e a I :=
    suppImage_mono ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      (ih J.card hJlt J rfl
        (Submodule.subset_span (mem_image_of_mem _ ((mem_face_iff_le hf hy _).2 hybJ))))
  have hvert : ∀ m, liftPt (t m) ∈ suppImage hf p e a I := by
    intro m; fin_cases m
    · exact vertex_mem_suppImage hi₁
    · exact vertex_mem_suppImage hi₂
    · exact hyT
  -- the sides
  have hE1 : (I.erase i₁).card < I.card := Finset.card_erase_lt_of_mem hi₁
  have hE2 : (I.erase i₂).card < I.card := Finset.card_erase_lt_of_mem hi₂
  have hybE1 : pt ℒ yb ≤ cflatP ℒ p (I.erase i₁) :=
    hybJ.trans ((cflatP_le_iff hF).2 (Finset.erase_subset _ _))
  have hybE2 : pt ℒ yb ≤ cflatP ℒ p (I.erase i₂) := by
    refine hybJ.trans ((cflatP_le_iff hF).2 fun m hm => ?_)
    simp only [J, Finset.mem_erase] at hm ⊢; exact ⟨hm.1, hm.2.2⟩
  have hside : ∀ m, spanLift (ProjectiveFaces.Triangle.side Pl t m) ≤ suppImage hf p e a I := by
    intro m
    obtain ⟨hGl, hm1, hm2, -⟩ := ProjectiveFaces.Triangle.side_spec hPc hPv hPP hT m
    fin_cases m
    · -- side through `e i₂` and `y`
      have hsub := lineFace_sub hP hd hQ hGl hne₂ (hF.vertex i₂) hy hm1 hm2
        ((pt_le_cflatP_iff hF i₂ _).2 hi₂') hybE1
      exact (spanLift_mono hsub).trans ((ih _ hE1 _ rfl).trans (suppImage_mono
        (Finset.erase_subset _ _)))
    · -- side through `y` and `e i₁`
      have hsub := lineFace_sub hP hd hQ hGl hne₁.symm hy (hF.vertex i₁) hm1 hm2 hybE2
        ((pt_le_cflatP_iff hF i₁ _).2 (Finset.mem_erase.2 ⟨h12, hi₁⟩))
      exact (spanLift_mono hsub).trans ((ih _ hE2 _ rfl).trans (suppImage_mono
        (Finset.erase_subset _ _)))
    · -- side through `e i₁` and `e i₂`
      have hsub := lineFace_sub hP hd hQ hGl hne₁₂ (hF.vertex i₁) (hF.vertex i₂) hm1 hm2
        (le_sup_left : pt ℒ (p i₁) ≤ L) (le_sup_right : pt ℒ (p i₂) ≤ L)
      exact (spanLift_mono hsub).trans (edge_le_suppImage hF ha hi₁ hi₂ h12)
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (hvert m))
    (Submodule.sum_mem _ fun m _ => hside m (hs m).1.1)

end Main

end ProjectiveFaces.Frame
