module

public import ProjectiveFaces.Frame

/-!
# Deleting the entries of a frame decomposition outside a retained set

Fix a frame `e₀, …, e_r` of `K` with vertex coordinates, so that
`E_K = ⊕_i ℝ (1, e_i) ⊕ ⊕_{i<j} X_{ij}` (`ProjectiveFaces.Frame.frameDecomp`). For a set `I` of
indices, `keepSlots I` keeps the entries `ℝ (1, e_i)`, `i ∈ I`, and `X_{ij}`, `i, j ∈ I`, and deletes
the others. With `F_I` the face spanned by `e_i`, `i ∈ I`, and `T = F_{Iᶜ}`:

* `keepSlots I` fixes `E_{F_I}` and kills `E_T` (`keepSlots_fix`, `keepSlots_kill`);
* for `|I| ≥ 2` and an extreme point `x` outside `T`, `keepSlots I (1, x) = λ (1, q)` with `λ > 0`,
  where `q` is the extreme point of the point face `(x ∨ T) ∧ F_I` (`projectExtreme`).

This is the deletion step in the proof of the paper's Theorem 5.2 (higher rank). The second item
uses the smoothness of line faces at their extreme points: on the line through `x` and `q`, the
point `t` on `T` is smooth, so all supporting functionals vanishing at `t` are proportional there.
-/

@[expose] public section

namespace ProjectiveFaces.Compression

open Set Module Order
open ProjectiveFacesTargets
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence
open ProjectiveFaces.Projection (spanLift)
open ProjectiveFaces.Frame

variable {N : ℕ} {K : Set (U N)} {P : Type} {ℒ : Set (Set P)} {r : ℕ} {n : ℕ}

/-- Keep the coordinates indexed in `I` (vertex entries `i ∈ I`, side entries `i, j ∈ I`) and set
the others to zero. -/
noncomputable def restrictCoords (hf : Flat ℒ ≃o Face K) (p : Fin n → P) (a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ))
    (I : Finset (Fin n)) : FrameDom hf p a →ₗ[ℝ] FrameDom hf p a where
  toFun v := (fun i => if i ∈ I then v.1 i else 0,
    fun q => if q.1.1 ∈ I ∧ q.1.2 ∈ I then v.2 q else 0)
  map_add' v w := by
    refine Prod.ext (funext fun i => ?_) (funext fun q => ?_)
    · simp only [Prod.fst_add, Pi.add_apply]; split_ifs <;> simp
    · simp only [Prod.snd_add, Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by
    refine Prod.ext (funext fun i => ?_) (funext fun q => ?_)
    · simp only [Prod.smul_fst, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp
    · simp only [Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

section Restrict

variable {hf : Flat ℒ ≃o Face K} {p : Fin n → P} {a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)}
  {I : Finset (Fin n)} (v : FrameDom hf p a)

theorem restrictCoords_fst (i : Fin n) :
    (restrictCoords hf p a I v).1 i = if i ∈ I then v.1 i else 0 := rfl

theorem restrictCoords_snd (q : Pair n) :
    (restrictCoords hf p a I v).2 q = if q.1.1 ∈ I ∧ q.1.2 ∈ I then v.2 q else 0 := rfl

theorem restrictCoords_of_mem {v : FrameDom hf p a} (hv : v ∈ supp hf p a I) :
    restrictCoords hf p a I v = v := by
  refine Prod.ext (funext fun i => ?_) (funext fun q => ?_)
  · rw [restrictCoords_fst]; split_ifs with h
    · rfl
    · exact (hv.1 i h).symm
  · rw [restrictCoords_snd]; split_ifs with h
    · rfl
    · exact (hv.2 q h).symm

theorem restrictCoords_of_mem_compl {v : FrameDom hf p a} (hv : v ∈ supp hf p a Iᶜ) :
    restrictCoords hf p a I v = 0 := by
  refine Prod.ext (funext fun i => ?_) (funext fun q => ?_)
  · rw [restrictCoords_fst]; split_ifs with h
    · exact hv.1 i (by simpa using h)
    · rfl
  · rw [restrictCoords_snd]; split_ifs with h
    · exact hv.2 q (by simp [h.1])
    · rfl

end Restrict

section Main

variable (hP : IsProjectiveSpace ℒ) (hKc : IsCompact K) (hcv : Convex ℝ K) (hd : HasProjDim ℒ r)
  (hr : 2 ≤ r) {hf : Flat ℒ ≃o Face K} (hn : n = r + 1) {p : Fin n → P} {e : Fin n → U N}
  (hF : IsFrame hf p e) {a : Fin n → (ℝ × U N →ₗ[ℝ] ℝ)} (ha : IsVertexCoords hf p e a)

/-- **Deletion of the entries outside `I`**: the linear endomorphism of `E_K` that keeps the
vertex entries `ℝ (1, e_i)`, `i ∈ I`, and the side entries `X_{ij}`, `i, j ∈ I`, of the frame
decomposition and deletes the others. -/
noncomputable def keepSlots (I : Finset (Fin n)) : spanLift K →ₗ[ℝ] spanLift K :=
  (frameEquiv hP hKc hcv hd hr hn hF ha).toLinearMap ∘ₗ restrictCoords hf p a I ∘ₗ
    (frameEquiv hP hKc hcv hd hr hn hF ha).symm.toLinearMap

theorem keepSlots_frameEquiv (I : Finset (Fin n)) (v : FrameDom hf p a) :
    keepSlots hP hKc hcv hd hr hn hF ha I (frameEquiv hP hKc hcv hd hr hn hF ha v) =
      frameEquiv hP hKc hcv hd hr hn hF ha (restrictCoords hf p a I v) := by
  simp [keepSlots]

/-- A point of an extreme point's lift lies in `E_K`. -/
theorem liftPt_mem {x : U N} (hx : x ∈ K) : liftPt x ∈ spanLift K :=
  Submodule.subset_span (mem_image_of_mem _ hx)

include hP hKc hd hF ha in
/-- The frame coordinates of a vector of `E_{F_J}` are supported on `J`. -/
theorem symm_mem_supp {J : Finset (Fin n)} {z : ℝ × U N}
    (hz : z ∈ spanLift (hf (cflatP ℒ p J)).1) (hzK : z ∈ spanLift K) :
    (frameEquiv hP hKc hcv hd hr hn hF ha).symm ⟨z, hzK⟩ ∈ supp hf p a J := by
  obtain ⟨v, hv, hvz⟩ := spanLift_le_suppImage hP hKc hd hF ha J hz
  have : frameEquiv hP hKc hcv hd hr hn hF ha v = ⟨z, hzK⟩ :=
    Subtype.ext ((frameEquiv_apply hP hKc hcv hd hr hn hF ha v).trans hvz)
  rw [← this, LinearEquiv.symm_apply_apply]
  exact hv

/-- `keepSlots I` fixes `E_{F_I}`. -/
theorem keepSlots_fix (I : Finset (Fin n)) {z : ℝ × U N}
    (hz : z ∈ spanLift (hf (cflatP ℒ p I)).1) (hzK : z ∈ spanLift K) :
    keepSlots hP hKc hcv hd hr hn hF ha I ⟨z, hzK⟩ = ⟨z, hzK⟩ := by
  have h := symm_mem_supp hP hKc hcv hd hr hn hF ha hz hzK
  simp only [keepSlots, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rw [restrictCoords_of_mem h, LinearEquiv.apply_symm_apply]

/-- `keepSlots I` kills `E_T`, `T = F_{Iᶜ}`. -/
theorem keepSlots_kill (I : Finset (Fin n)) {z : ℝ × U N}
    (hz : z ∈ spanLift (hf (cflatP ℒ p Iᶜ)).1) (hzK : z ∈ spanLift K) :
    keepSlots hP hKc hcv hd hr hn hF ha I ⟨z, hzK⟩ = 0 := by
  have h := symm_mem_supp hP hKc hcv hd hr hn hF ha hz hzK
  simp only [keepSlots, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rw [restrictCoords_of_mem_compl h, map_zero]

/-- **Discarded rays go to zero**: an extreme point whose point flat lies in `T = F_{Iᶜ}`. -/
theorem keepSlots_discard (I : Finset (Fin n)) {b : P} {x : U N} (hx : (hf (pt ℒ b)).1 = {x})
    (hb : pt ℒ b ≤ cflatP ℒ p Iᶜ) :
    keepSlots hP hKc hcv hd hr hn hF ha I ⟨liftPt x, liftPt_mem (vertex_extreme hf hx).1⟩ = 0 :=
  keepSlots_kill hP hKc hcv hd hr hn hF ha I
    (Submodule.subset_span (mem_image_of_mem _ ((mem_face_iff_le hf hx _).2 hb))) _

include hP hd hn hF in
/-- A flat below every opposite hyperplane `oppFlat i`, `i ∈ J`, lies in `F_{univ ∖ J}`. -/
theorem le_cflatP_sdiff {A : Flat ℒ} (J : Finset (Fin n)) (h : ∀ i ∈ J, A ≤ oppFlat ℒ p i) :
    A ≤ cflatP ℒ p (Finset.univ \ J) := by
  induction J using Finset.induction_on with
  | empty => rw [Finset.sdiff_empty, cflatP_univ hP hd hn hF]; exact le_top
  | @insert i J hiJ ih =>
    have h1 := ih fun m hm => h m (Finset.mem_insert_of_mem hm)
    have h2 := h i (Finset.mem_insert_self i J)
    have h3 := le_inf h1 h2
    rw [oppFlat, cflatP_inf hP hd hF] at h3
    convert h3 using 2
    ext m; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_inter, Finset.mem_erase, ne_eq]; tauto

/-- **Deletion sends an outside extreme ray to a positive multiple of its projection.** Let
`|I| ≥ 2`, `T = F_{Iᶜ}` and `x` the extreme point of a point flat `b` not in `T`. Then
`(T ∨ b) ∧ F_I` is a point flat with extreme point `q`, and `keepSlots I (1, x) = λ (1, q)` for
some `λ > 0`. -/
theorem projectExtreme (I : Finset (Fin n)) (hI : 2 ≤ I.card) {b : P} {x : U N}
    (hx : (hf (pt ℒ b)).1 = {x}) (hbT : ¬ pt ℒ b ≤ cflatP ℒ p Iᶜ) :
    ∃ q : U N, (hf ((cflatP ℒ p Iᶜ ⊔ pt ℒ b) ⊓ cflatP ℒ p I)).1 = {q} ∧
      ∃ c : ℝ, 0 < c ∧
        (keepSlots hP hKc hcv hd hr hn hF ha I
          ⟨liftPt x, liftPt_mem (vertex_extreme hf hx).1⟩ : ℝ × U N) = c • liftPt q := by
  have := isModularLattice hP
  set T := cflatP ℒ p Iᶜ with hTdef
  set FI := cflatP ℒ p I with hFIdef
  set B := T ⊔ pt ℒ b
  have hIn : I.card ≤ n := by simpa using Finset.card_le_univ I
  have hTr : rank T = n - I.card := by
    rw [hTdef, rank_cflatP hP hd hF, Finset.card_compl, Fintype.card_fin]
  have hFr : rank FI = I.card := rank_cflatP hP hd hF I
  have hTF : T ⊔ FI = ⊤ := by
    rw [hTdef, hFIdef, cflatP, cflatP, ← cflat_union,
      show Iᶜ ∪ I = (Finset.univ : Finset (Fin n)) by ext m; by_cases m ∈ I <;> simp [*]]
    exact cflatP_univ hP hd hn hF
  have htop : rank (⊤ : Flat ℒ) = n := by rw [rank_top hd]; omega
  have hBr : rank B = n - I.card + 1 := by
    rw [rank_sup_atom (isAtom_pt b) hbT (height_ne_top' hd _), hTr]
  have hBF : B ⊔ FI = ⊤ := top_le_iff.1 (hTF ▸ sup_le_sup_right le_sup_left _)
  have hrk := rankFormula B FI (height_ne_top' hd _)
  rw [hBF, htop, hBr, hFr] at hrk
  obtain ⟨qb, hqb⟩ := exists_pt_of_rank_one hd (show rank (B ⊓ FI) = 1 by omega)
  obtain ⟨q, hq⟩ := exists_vertex hf hKc qb
  refine ⟨q, by rw [hqb]; exact hq, ?_⟩
  have hqbB : pt ℒ qb ≤ B := hqb ▸ inf_le_left
  have hqbF : pt ℒ qb ≤ FI := hqb ▸ inf_le_right
  have hqK : q ∈ K := (vertex_extreme hf hq).1
  have hxK : x ∈ K := (vertex_extreme hf hx).1
  have hqFI : liftPt q ∈ spanLift (hf FI).1 :=
    Submodule.subset_span (mem_image_of_mem _ ((mem_face_iff_le hf hq FI).2 hqbF))
  by_cases hbq : b = qb
  · -- `x` already lies in `F_I`
    subst hbq
    have hxq : x = q := Set.singleton_eq_singleton_iff.1 (hx.symm.trans hq)
    subst hxq
    refine ⟨1, one_pos, ?_⟩
    rw [keepSlots_fix hP hKc hcv hd hr hn hF ha I hqFI, one_smul]
  -- the line `M` through `b` and `qb` meets `T` in a point `tb`
  set M := pt ℒ b ⊔ pt ℒ qb
  have hM2 : rank M = 2 := rank_atom_sup_atom (isAtom_pt b) (isAtom_pt qb)
    (fun h => hbq (pt_injective h)) (height_ne_top' hd _)
  have hMB : M ≤ B := sup_le le_sup_right hqbB
  have hMT : M ⊔ T = B := le_antisymm (sup_le hMB le_sup_left)
    (sup_le le_sup_right (le_sup_left.trans le_sup_left))
  have hrk2 := rankFormula M T (height_ne_top' hd _)
  rw [hMT, hBr, hM2, hTr] at hrk2
  obtain ⟨tb, htb⟩ := exists_pt_of_rank_one hd (show rank (M ⊓ T) = 1 by omega)
  obtain ⟨t, ht⟩ := exists_vertex hf hKc tb
  have htM : pt ℒ tb ≤ M := htb ▸ inf_le_left
  have htT : pt ℒ tb ≤ T := htb ▸ inf_le_right
  have hs := smoothAt_vertex hf hP hKc hd hr hM2 (pt_le_iff.1 htM) ht
  -- `M` is also spanned by `b` and `tb`
  have hbt : b ≠ tb := fun h => hbT (h ▸ htT)
  have hMbt : pt ℒ b ⊔ pt ℒ tb = M := eq_of_le_of_rank_eq (sup_le le_sup_left htM)
    (height_ne_top' hd _) (by rw [hM2, rank_atom_sup_atom (isAtom_pt b) (isAtom_pt tb)
      (fun h => hbt (pt_injective h)) (height_ne_top' hd _)])
  -- a reference coordinate `a i₀`, `i₀ ∈ I`, positive at `q`
  obtain ⟨i₀, hi₀, hqi⟩ : ∃ i₀ ∈ I, ¬ pt ℒ qb ≤ oppFlat ℒ p i₀ := by
    by_contra hcon
    push Not at hcon
    have h1 := le_cflatP_sdiff hP hd hn hF I hcon
    rw [← Finset.compl_eq_univ_sdiff] at h1
    have h2 : pt ℒ qb ≤ T ⊓ FI := le_inf h1 hqbF
    rw [hTdef, hFIdef, cflatP_inf hP hd hF,
      show Iᶜ ∩ I = ∅ by ext m; simp, cflatP, cflat_empty] at h2
    exact (isAtom_pt qb).1 (le_bot_iff.1 h2)
  have hTopp : T ≤ oppFlat ℒ p i₀ := (cflatP_le_iff hF).2 fun m hm => by
    simp only [Finset.mem_compl] at hm
    exact Finset.mem_erase.2 ⟨fun h => hm (h ▸ hi₀), Finset.mem_univ _⟩
  have ha₀ := (ha i₀).1
  have hfq : 0 < a i₀ (liftPt q) :=
    ha₀.pos (face_convex hf _) hqK fun h => hqi ((mem_face_iff_le hf hq _).1 h)
  have hfx : 0 < a i₀ (liftPt x) := by
    refine ha₀.pos (face_convex hf _) hxK fun h => hqi ?_
    have hb := (mem_face_iff_le hf hx _).1 h
    exact (le_sup_right : pt ℒ qb ≤ M).trans
      (hMbt.symm.le.trans (sup_le hb (htT.trans hTopp)))
  have hft : a i₀ (liftPt t) = 0 :=
    ha₀.zero_of_mem ((mem_face_iff_le hf ht _).2 (htT.trans hTopp))
  set c := a i₀ (liftPt x) / a i₀ (liftPt q)
  refine ⟨c, div_pos hfx hfq, ?_⟩
  -- lifts of `x` and `q` lie in `E_M`
  have hxM : liftPt x ∈ spanLift (hf M).1 :=
    Submodule.subset_span (mem_image_of_mem _ ((mem_face_iff_le hf hx M).2 le_sup_left))
  have hqM : liftPt q ∈ spanLift (hf M).1 :=
    Submodule.subset_span (mem_image_of_mem _ ((mem_face_iff_le hf hq M).2 le_sup_right))
  -- every pair-hyperplane functional sees `x` as `c` times `q`
  have hcross : ∀ i j : Fin n, i ∈ I → j ∈ I → i ≠ j → ∀ s ∈ (edge ℒ p i j : Set P), ∀ g,
      IsExposing K (hf (hypFlat ℒ p i j s)).1 g → g (liftPt x) = c * g (liftPt q) := by
    intro i j hi hj _ s _ g hg
    have hThyp : T ≤ hypFlat ℒ p i j s := le_sup_of_le_right ((cflatP_le_iff hF).2 fun m hm => by
      simp only [Finset.mem_compl] at hm
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rintro (rfl | rfl) <;> contradiction)
    have hgt : g (liftPt t) = 0 := hg.zero_of_mem ((mem_face_iff_le hf ht _).2 (htT.trans hThyp))
    have h := cross_of_smooth hs (f₁ := a i₀) (f₂ := g)
      (fun y hy => ha₀.nonneg (face_subset hf M hy)) hft
      (fun y hy => hg.nonneg (face_subset hf M hy)) hgt hxM hqM
    simp only [c]
    field_simp
    linarith
  -- compare coordinates
  set E := frameEquiv hP hKc hcv hd hr hn hF ha
  set v := E.symm ⟨liftPt x, liftPt_mem hxK⟩
  have hvx : assemble hf p e a v = liftPt x := by
    rw [← frameEquiv_apply hP hKc hcv hd hr hn hF ha, LinearEquiv.apply_symm_apply]
  set w := E.symm ⟨liftPt q, liftPt_mem hqK⟩
  have hwq : assemble hf p e a w = liftPt q := by
    rw [← frameEquiv_apply hP hKc hcv hd hr hn hF ha, LinearEquiv.apply_symm_apply]
  have hwI : w ∈ supp hf p a I := symm_mem_supp hP hKc hcv hd hr hn hF ha hqFI _
  set u := restrictCoords hf p a I v - c • w
  have hpair : ∀ (i j : Fin n) (hij : i < j), i ∈ I → j ∈ I →
      u.1 i = 0 ∧ u.1 j = 0 ∧ u.2 ⟨(i, j), hij⟩ = 0 := by
    intro i j hij hi hj
    refine pair_zero hP hKc hcv hd hr hn hF ha hij u fun s hs g hg => ?_
    have h1 := g_assemble hP hKc hd hr hF ha hg hij (restrictCoords hf p a I v)
    have h2 := g_assemble hP hKc hd hr hF ha hg hij v
    simp only [restrictCoords_fst, restrictCoords_snd, hi, hj, and_self, ↓reduceIte] at h1
    rw [← h2, hvx] at h1
    rw [map_sub, map_smul, map_sub, map_smul, h1, hwq, smul_eq_mul,
      hcross i j hi hj hij.ne s hs g hg, sub_self]
  have hu : u = 0 := by
    refine Prod.ext (funext fun i => ?_) (funext fun q' => ?_)
    · by_cases hi : i ∈ I
      · obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (by omega : 1 < I.card) i
        rcases lt_or_gt_of_ne hji with h | h
        · exact (hpair j i h hj hi).2.1
        · exact (hpair i j h hi hj).1
      · simp only [u, Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply,
          restrictCoords_fst, hi, ↓reduceIte, hwI.1 i hi, smul_zero, sub_zero, Prod.fst_zero,
          Pi.zero_apply]
    · by_cases hq' : q'.1.1 ∈ I ∧ q'.1.2 ∈ I
      · exact (hpair q'.1.1 q'.1.2 q'.2 hq'.1 hq'.2).2.2
      · simp only [u, Prod.snd_sub, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply,
          restrictCoords_snd, hq', ↓reduceIte, hwI.2 q' hq', smul_zero, sub_zero, Prod.snd_zero,
          Pi.zero_apply]
  have hr' : restrictCoords hf p a I v = c • w := sub_eq_zero.1 hu
  simp only [keepSlots, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rw [frameEquiv_apply, hr', map_smul, hwq]

end Main

end ProjectiveFaces.Compression
