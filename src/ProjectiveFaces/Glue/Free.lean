module

public import ProjectiveFaces.Glue.Triple

/-!
# The last column ranges freely

Proof of Theorem 5.2, induction step. Let `ω` be a frame index and `J` a set of smaller indices.
For every choice of vectors `u_s ∈ X_{sω}`, `s ∈ J`, some extreme point `x` of the face
`F_{J ∪ {ω}}` has `a_ω(1, x) > 0` and frame coordinates `x_{sω} = a_ω(1, x) u_s` for all `s ∈ J`
(`lastColumnFree`).

On each line `L_{sω}` the chart of Proposition 4.2(i) (`edgeChart`, from the plane through a third
frame point) gives an extreme point `σ_s` with coordinates proportional to `(u_s, 1)`. The
hyperplanes `H_s = σ_s ∨ F_{[n] ∖ {s, ω}}` meet `F_{J ∪ {ω}}` in a nonzero flat, and none of its
points lies in `F_J`; for a point `x` of it, the deletion of all entries except those at `s, ω`
(`ProjectiveFaces.Compression.projectExtreme`) sends `(1, x)` to a positive multiple of `(1, σ_s)`,
which fixes the coordinate `x_{sω}`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Glue

open Set Module Order
open ProjectiveFacesTargets (U Flat Face Coef Mat cconj coef Idem PosCone Allowed)
open ProjectiveFaces.Homogeneous ProjectiveFaces.Incidence ProjectiveFaces.Frame
  ProjectiveFaces.Compression ProjectiveFaces.Minors ProjectiveFaces.Herm
open ProjectiveFaces.Projection (spanLift IsExposingFamily)
open ProjectiveFaces.Triangle (IsTriangle side vcoord sideSpace)

set_option linter.unusedSectionVars false

variable {N : ℕ} {K : Set (U N)} {P : Type} {ℒ : Set (Set P)} {r : ℕ} {n : ℕ}
  {hf : Flat ℒ ≃o Face K} {p : Fin n → P} {e : Fin n → U N} {a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)}

namespace Ctx

variable (C : Ctx hf r p e a)
include C

/-- An extreme point of a face of `K` is the extreme point of a point flat. -/
theorem exists_pt_of_extreme_face {A : Flat ℒ} {x : U N} (hx : x ∈ (hf A).1.extremePoints ℝ) :
    ∃ b : P, (hf (pt ℒ b)).1 = {x} := by
  have := isModularLattice C.hP
  have hxK : x ∈ K.extremePoints ℝ := (hf A).2.2.extremePoints_subset_extremePoints hx
  obtain ⟨B, hB, hBx⟩ := exists_isAtom_of_extreme hf C.hKc hxK
  obtain ⟨b, rfl⟩ := isAtom_iff.1 hB
  exact ⟨b, hBx⟩

/-- **The chart of a line of the frame** (Proposition 4.2(i) on the line `L_{sω}`): for every
`x ∈ X_{sω}` there is an extreme point `σ ≠ e_s` of the face of `L_{sω}` whose frame coordinates
satisfy `σ_{sω} = σ_ω x` with `σ_ω > 0`. -/
theorem edgeChart {s ω t : Fin n} (hsω : s < ω) (hst : s ≠ t) (htω : t ≠ ω)
    (x : sideSp hf p a s ω) :
    ∃ (b : P) (σ : U N) (hσ : (hf (pt ℒ b)).1 = {σ}), pt ℒ b ≤ edge ℒ p s ω ∧ b ≠ p s ∧
      0 < (C.crd ⟨liftPt σ, liftPt_mem (vertex_extreme hf hσ).1⟩).1 ω ∧
      ((C.crd ⟨liftPt σ, liftPt_mem (vertex_extreme hf hσ).1⟩).2 ⟨(s, ω), hsω⟩ : ℝ × U N) =
        (C.crd ⟨liftPt σ, liftPt_mem (vertex_extreme hf hσ).1⟩).1 ω • (x : ℝ × U N) := by
  have := isModularLattice C.hP
  obtain ⟨h', hh, hT, -, hs1, -, hv0, -, hv2⟩ := C.planeBridge hst hsω.ne htω
  set Q := cflatP ℒ p {s, t, ω}
  have hQ : height Q = 3 := by
    have h3 := height_eq_of_rank C.hd (rank_cflatP C.hP C.hd C.hF {s, t, ω})
    rw [h3, Finset.card_insert_of_notMem (by simp [hst, hsω.ne]),
      Finset.card_pair htω]; rfl
  set Pl := (hf Q).1
  have hPc := face_compact hf C.hKc Q
  have hPv := face_convex hf Q
  have hPP := planeRestriction C.hP C.hKc hf hQ
  set T : Fin 3 → U N := ![e s, e t, e ω]
  have hX1 : sideSpace Pl h' T 1 = sideSp hf p a s ω := by
    show spanLift (side Pl T 1) ⊓ LinearMap.ker (vcoord Pl h' T 2) ⊓
      LinearMap.ker (vcoord Pl h' T 0) = _
    rw [hs1, hv2, hv0, inf_right_comm]; rfl
  have hx' : (x : ℝ × U N) ∈ sideSpace Pl h' T 1 := by rw [hX1]; exact x.2
  obtain ⟨QX, -, -, -, -, -, -, -, hline, -⟩ :=
    ProjectiveFaces.Norm.chartComposition hPc hPv hPP hh hT
  obtain ⟨σ, ⟨⟨hσs, hσe⟩, hσ0, τ, hτ, hτe⟩, -⟩ := hline ⟨x.1, hx'⟩
  obtain ⟨b, hb⟩ := C.exists_pt_of_extreme_face hσe
  have hbS : pt ℒ b ≤ edge ℒ p s ω := by
    rw [hs1] at hσs; exact (mem_face_iff_le hf hb _).1 hσs
  have hbs : b ≠ p s := by
    rintro rfl
    rw [C.hF.vertex s] at hb
    exact hσ0 (Set.singleton_eq_singleton_iff.1 hb).symm
  refine ⟨b, σ, hb, hbS, hbs, ?_⟩
  have hsp : (⟨liftPt σ, liftPt_mem (vertex_extreme hf hb).1⟩ : spanLift K) =
      τ⁻¹ • (QX ⟨x.1, hx'⟩ • (⟨liftPt (e s), C.vertex_mem_spanLiftK s⟩ : spanLift K) +
        ⟨liftPt (e ω), C.vertex_mem_spanLiftK ω⟩ + ⟨x.1, C.side_mem_spanLift x.2⟩) := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, Submodule.coe_add]
    have : liftPt σ = τ⁻¹ • (τ • liftPt σ) := by rw [smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]
    rw [this, hτe]; rfl
  rw [hsp, map_smul, map_add, map_add, map_smul, C.crd_vertex, C.crd_vertex,
    C.crd_side hsω x.2]
  have hne : s ≠ ω := hsω.ne
  refine ⟨?_, ?_⟩
  · simp [hne.symm, inv_pos.2 hτ]
  · simp [hne.symm]

/-- Meeting a hyperplane lowers the rank by at most one. -/
theorem rank_inf_coatom {A H : Flat ℒ} (hH : IsCoatom H) : rank A ≤ rank (A ⊓ H) + 1 := by
  have := isModularLattice C.hP
  have hf1 := rankFormula A H (height_ne_top' C.hd _)
  have h2 : rank (A ⊔ H) ≤ rank (⊤ : Flat ℒ) := rank_le_rank le_top (height_ne_top' C.hd _)
  have h3 := rank_covBy hH.covBy_top (height_ne_top' C.hd _)
  omega

/-- The hyperplane `σ ∨ F_{[n] ∖ {s, ω}}` through a point `σ ≠ e_s` of the line `L_{sω}` meets
that line in `σ` only. -/
theorem hyp_inf_edge {s ω : Fin n} (hsω : s ≠ ω) {b : P} (hb : pt ℒ b ≤ edge ℒ p s ω) :
    hypFlat ℒ p s ω b ⊓ edge ℒ p s ω = pt ℒ b := by
  have := isModularLattice C.hP
  have hH := (hyp_coatom C.hP C.hd C.hn C.hF hsω (pt_le_iff.1 hb)).1
  have hsup : hypFlat ℒ p s ω b ⊔ edge ℒ p s ω = ⊤ := by
    apply top_le_iff.1
    rw [← edge_sup_compl C.hP C.hd C.hn C.hF (i := s) (j := ω)]
    exact sup_le le_sup_right (le_sup_right.trans le_sup_left)
  have hf1 := rankFormula (hypFlat ℒ p s ω b) (edge ℒ p s ω) (height_ne_top' C.hd _)
  rw [hsup, rank_covBy hH.covBy_top (height_ne_top' C.hd _),
    rank_edge C.hP C.hd C.hF hsω] at hf1
  have hle : pt ℒ b ≤ hypFlat ℒ p s ω b ⊓ edge ℒ p s ω := le_inf le_sup_left hb
  have hr : rank (pt ℒ b) = rank (hypFlat ℒ p s ω b ⊓ edge ℒ p s ω) := by
    rw [rank_pt]; omega
  exact (eq_of_le_of_rank_eq hle (height_ne_top' C.hd _) hr).symm

/-- **The last column ranges freely** (proof of Theorem 5.2). For a frame index `ω`, a set `J` of
smaller indices and vectors `u_s ∈ X_{sω}`, some extreme point `x` of `F_{J ∪ {ω}}` has
`a_ω(1, x) > 0` and frame coordinates `x_{sω} = a_ω(1, x) u_s` for every `s ∈ J`. -/
theorem lastColumnFree {ω : Fin n} (J : Finset (Fin n)) (hJ : ∀ s ∈ J, s < ω)
    (u : ∀ s : Fin n, sideSp hf p a s ω) :
    ∃ (b : P) (x : U N) (hx : (hf (pt ℒ b)).1 = {x}), pt ℒ b ≤ cflatP ℒ p (insert ω J) ∧
      0 < a ω (liftPt x) ∧ ∀ s (hs : s ∈ J),
        ((C.crd ⟨liftPt x, liftPt_mem (vertex_extreme hf hx).1⟩).2 ⟨(s, ω), hJ s hs⟩ :
          ℝ × U N) = a ω (liftPt x) • (u s : ℝ × U N) := by
  classical
  have := isModularLattice C.hP
  have hn3 : 3 ≤ n := by have := C.hn; have := C.hr; omega
  have hωJ : ω ∉ J := fun h => lt_irrefl _ (hJ ω h)
  -- a third index for each line
  have hthird : ∀ s : Fin n, ∃ t : Fin n, s ≠ t ∧ t ≠ ω := by
    intro s
    obtain ⟨t, -, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({s, ω} : Finset (Fin n))) (t := Finset.univ)
      (by rw [Finset.card_univ, Fintype.card_fin]; exact (Finset.card_le_two).trans_lt (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    exact ⟨t, fun h => ht.1 h.symm, ht.2⟩
  have hc : ∀ s (hs : s ∈ J), ∃ (b : P) (σ : U N) (hσ : (hf (pt ℒ b)).1 = {σ}),
      pt ℒ b ≤ edge ℒ p s ω ∧ b ≠ p s ∧
      0 < (C.crd ⟨liftPt σ, liftPt_mem (vertex_extreme hf hσ).1⟩).1 ω ∧
      ((C.crd ⟨liftPt σ, liftPt_mem (vertex_extreme hf hσ).1⟩).2 ⟨(s, ω), hJ s hs⟩ :
        ℝ × U N) = (C.crd ⟨liftPt σ, liftPt_mem (vertex_extreme hf hσ).1⟩).1 ω •
          (u s : ℝ × U N) := by
    intro s hs
    obtain ⟨t, hst, htω⟩ := hthird s
    exact C.edgeChart (hJ s hs) hst htω (u s)
  choose bs σs hσs hbS hbs hpos hcoord using hc
  let H : Fin n → Flat ℒ := fun s => if hs : s ∈ J then hypFlat ℒ p s ω (bs s hs) else ⊤
  have hHs : ∀ s (hs : s ∈ J), H s = hypFlat ℒ p s ω (bs s hs) := fun s hs => by simp [H, hs]
  have hHc : ∀ s (hs : s ∈ J), IsCoatom (H s) := fun s hs => by
    rw [hHs s hs]
    exact (hyp_coatom C.hP C.hd C.hn C.hF (hJ s hs).ne (pt_le_iff.1 (hbS s hs))).1
  set G := cflatP ℒ p (insert ω J)
  set B := G ⊓ J.inf H
  -- `B` is not zero
  have hrk : ∀ T : Finset (Fin n), T ⊆ J → rank G ≤ rank (G ⊓ T.inf H) + T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert s T hsT ih =>
      intro hsub
      have h1 := ih ((Finset.subset_insert _ _).trans hsub)
      have h2 := C.rank_inf_coatom (A := G ⊓ T.inf H) (hHc s (hsub (Finset.mem_insert_self _ _)))
      rw [Finset.inf_insert, Finset.card_insert_of_notMem hsT,
        show G ⊓ (H s ⊓ T.inf H) = G ⊓ T.inf H ⊓ H s by rw [inf_comm (H s), ← inf_assoc]]
      omega
  have hGr : rank G = J.card + 1 := by
    rw [rank_cflatP C.hP C.hd C.hF, Finset.card_insert_of_notMem hωJ]
  have hB0 : B ≠ ⊥ := by
    intro h0
    have := hrk J le_rfl
    rw [show G ⊓ J.inf H = B from rfl, h0, ProjectiveFaces.Incidence.rank_bot] at this
    omega
  obtain ⟨c, hc, hcB⟩ := (eq_bot_or_exists_atom_le B).resolve_left hB0
  obtain ⟨b, rfl⟩ := isAtom_iff.1 hc
  obtain ⟨x, hx⟩ := exists_vertex hf C.hKc b
  have hbG : pt ℒ b ≤ G := hcB.trans inf_le_left
  have hbH : ∀ s (hs : s ∈ J), pt ℒ b ≤ hypFlat ℒ p s ω (bs s hs) := fun s hs => by
    rw [← hHs s hs]; exact hcB.trans (inf_le_right.trans (Finset.inf_le hs))
  -- the point is not in `F_J`
  have hbω : ¬ pt ℒ b ≤ oppFlat ℒ p ω := by
    intro hω
    have hopp : ∀ s ∈ insert ω J, pt ℒ b ≤ oppFlat ℒ p s := by
      intro s hs
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact hω
      have hbJ : pt ℒ b ≤ cflatP ℒ p J := by
        have := le_inf hbG hω
        rw [oppFlat, cflatP_inf C.hP C.hd C.hF] at this
        refine this.trans ((cflatP_le_iff C.hF).2 fun m hm => ?_)
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase] at hm
        rcases hm with ⟨rfl | hm, hne, -⟩
        · exact absurd rfl hne
        · exact hm
      -- `F_J ⊓ H_s = F_{J ∖ {s}}`
      have hsω := (hJ s hs).ne
      have hHc' := (hyp_coatom C.hP C.hd C.hn C.hF hsω (pt_le_iff.1 (hbS s hs))).1
      have hnot : ¬ cflatP ℒ p J ≤ hypFlat ℒ p s ω (bs s hs) := by
        intro hle
        have h1 : pt ℒ (p s) ≤ hypFlat ℒ p s ω (bs s hs) ⊓ edge ℒ p s ω :=
          le_inf (((pt_le_cflatP_iff C.hF s J).2 hs).trans hle) le_sup_left
        rw [C.hyp_inf_edge hsω (hbS s hs)] at h1
        exact hbs s hs (pt_injective ((isAtom_pt _).le_iff.1 h1 |>.resolve_left
          (isAtom_pt _).1)).symm
      have hD : cflatP ℒ p (J.erase s) ≤ cflatP ℒ p J ⊓ hypFlat ℒ p s ω (bs s hs) := by
        refine le_inf ((cflatP_le_iff C.hF).2 (Finset.erase_subset _ _))
          (le_trans ((cflatP_le_iff C.hF).2 fun m hm => ?_) le_sup_right)
        simp only [Finset.mem_erase] at hm
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or]
        exact ⟨hm.1, fun h => hωJ (h ▸ hm.2)⟩
      have hsup : cflatP ℒ p J ⊔ hypFlat ℒ p s ω (bs s hs) = ⊤ := by
        rcases hHc'.le_iff.1 (le_sup_right : hypFlat ℒ p s ω (bs s hs) ≤
            cflatP ℒ p J ⊔ hypFlat ℒ p s ω (bs s hs)) with h | h
        · exact h
        · exact absurd (by rw [← h]; exact le_sup_left) hnot
      have hf1 := rankFormula (cflatP ℒ p J) (hypFlat ℒ p s ω (bs s hs)) (height_ne_top' C.hd _)
      rw [hsup, rank_covBy hHc'.covBy_top (height_ne_top' C.hd _),
        rank_cflatP C.hP C.hd C.hF] at hf1
      have hDr := rank_cflatP C.hP C.hd C.hF (J.erase s)
      rw [Finset.card_erase_of_mem hs] at hDr
      have heq := eq_of_le_of_rank_eq hD (height_ne_top' C.hd _) (by
        rw [hDr]; have := Finset.card_pos.2 ⟨s, hs⟩; omega)
      have : pt ℒ b ≤ cflatP ℒ p (J.erase s) := heq ▸ le_inf hbJ (hbH s hs)
      exact this.trans ((cflatP_le_iff C.hF).2 fun m hm => by
        simp only [Finset.mem_erase] at hm ⊢; exact ⟨hm.1, Finset.mem_univ _⟩)
    have h1 := le_cflatP_sdiff C.hP C.hd C.hn C.hF (insert ω J) hopp
    have h2 := le_inf hbG h1
    rw [cflatP_inf C.hP C.hd C.hF, Finset.inter_sdiff_self, cflatP, cflat_empty] at h2
    exact (isAtom_pt b).1 (le_bot_iff.1 h2)
  have hxK := (vertex_extreme hf hx).1
  have hax : 0 < a ω (liftPt x) :=
    (C.ha ω).1.pos (face_convex hf _) hxK fun h => hbω ((mem_face_iff_le hf hx _).1 h)
  refine ⟨b, x, hx, hbG, hax, fun s hs => ?_⟩
  -- the coordinate on `X_{sω}`
  have hsω := (hJ s hs).ne
  have hI : 2 ≤ ({s, ω} : Finset (Fin n)).card := by rw [Finset.card_pair hsω]
  have hbT : ¬ pt ℒ b ≤ cflatP ℒ p {s, ω}ᶜ := fun h => hbω (h.trans ((cflatP_le_iff C.hF).2
    fun m hm => by simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
      not_or] at hm; exact Finset.mem_erase.2 ⟨hm.2, Finset.mem_univ _⟩))
  obtain ⟨q, hq, c', hc', hkeep⟩ := projectExtreme C.hP C.hKc C.hcv C.hd C.hr C.hn C.hF C.ha
    {s, ω} hI hx hbT
  have hflat : (cflatP ℒ p {s, ω}ᶜ ⊔ pt ℒ b) ⊓ cflatP ℒ p {s, ω} = pt ℒ (bs s hs) := by
    have hle : (cflatP ℒ p {s, ω}ᶜ ⊔ pt ℒ b) ⊓ cflatP ℒ p {s, ω} ≤ pt ℒ (bs s hs) := by
      rw [← C.hyp_inf_edge hsω (hbS s hs), edge_eq_cflatP]
      refine inf_le_inf_right _ (sup_le ?_ (hbH s hs))
      rw [Finset.compl_eq_univ_sdiff]; exact le_sup_right
    refine ((isAtom_pt _).le_iff.1 hle).resolve_left fun h0 => ?_
    rw [h0, coe_bot_face hf] at hq
    exact (Set.singleton_ne_empty q) hq.symm
  rw [hflat, hσs s hs] at hq
  have hqσ : q = σs s hs := (Set.singleton_eq_singleton_iff.1 hq).symm
  subst hqσ
  -- compare coordinates through the deletion
  set I : Finset (Fin n) := {s, ω}
  have hkeep' : keepSlots C.hP C.hKc C.hcv C.hd C.hr C.hn C.hF C.ha I
      ⟨liftPt x, liftPt_mem hxK⟩ =
      c' • (⟨liftPt (σs s hs), liftPt_mem (vertex_extreme hf (hσs s hs)).1⟩ : spanLift K) :=
    Subtype.ext hkeep
  have hcr := congrArg C.crd hkeep'
  rw [map_smul] at hcr
  have hcr' : restrictCoords hf p a I (C.crd ⟨liftPt x, liftPt_mem hxK⟩) =
      c' • C.crd ⟨liftPt (σs s hs), liftPt_mem (vertex_extreme hf (hσs s hs)).1⟩ := by
    rw [← hcr]
    simp [keepSlots, Ctx.crd, Ctx.E]
  have h1 := congrArg (fun v : FrameDom hf p a => v.1 ω) hcr'
  have h2 := congrArg (fun v : FrameDom hf p a => (v.2 ⟨(s, ω), hJ s hs⟩ : ℝ × U N)) hcr'
  simp only [restrictCoords_fst, restrictCoords_snd, I, Finset.mem_insert, Finset.mem_singleton,
    or_true, true_or, and_self, ↓reduceIte, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
    smul_eq_mul, Submodule.coe_smul] at h1 h2
  rw [h2, hcoord s hs, smul_smul, ← h1, C.crd_fst]

end Ctx

end ProjectiveFaces.Glue
