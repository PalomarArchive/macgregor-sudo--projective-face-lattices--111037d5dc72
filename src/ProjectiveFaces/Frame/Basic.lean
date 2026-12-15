module

public import ProjectiveFaces.Triangle
public import ProjectiveFaces.PlaneTopology
public import ProjectiveFaces.Incidence

/-!
# Projective spaces of faces: basic tools for frames

Setting of Section 5 of the paper. `K ⊆ ℝ^N` is a compact convex set and `hf` an order
isomorphism from the flats of a projective space `ℒ` of dimension `r` onto the faces of `K`.

* Lattice facts about flats: rank of the whole space, planes above a line, and the coordinate flats
  `cflat f I = ⨆ i ∈ I, f i` of an independent family of points (`rank_cflat`, `cflat_le_iff`,
  `cflat_inf`, `cflat_univ`).
* Faces: the extreme point of a point flat (`mem_face_iff`), line faces inside a plane face
  (`isLineFace_of_le`), and smoothness of every line face at each of its extreme points
  (`smoothAt_vertex`, from Proposition 3.5 applied in a plane face).
* `IsExposing K F g`: `g` is an exposing functional of the face `F` (Lemma 2.1).
* `cross_of_smooth`: two linear functionals that are nonnegative on a convex set `L` and vanish at
  a smooth point of `L` are proportional on the lifted span of `L`.
-/

@[expose] public section

namespace ProjectiveFaces.Frame

open Set Module Order
open ProjectiveFacesTargets
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence
open ProjectiveFaces.Projection (spanLift IsTangentSpan tangentSpan isTangentSpan_tangentSpan)
open ProjectiveFaces.Regular (SmoothAt IsSupportAt)

section Lattice

variable {P : Type} {ℒ : Set (Set P)} {r : ℕ}

theorem height_top_ne (hd : HasProjDim ℒ r) : height (⊤ : Flat ℒ) ≠ ⊤ := by
  rw [hasProjDim_iff_height.1 hd]
  exact_mod_cast ENat.natCast_ne_top (r + 1)

theorem height_ne_top' (hd : HasProjDim ℒ r) (x : Flat ℒ) : height x ≠ ⊤ :=
  height_ne_top_of_le le_top (height_top_ne hd)

theorem rank_top (hd : HasProjDim ℒ r) : rank (⊤ : Flat ℒ) = r + 1 := by
  have h := hasProjDim_iff_height.1 hd
  have h' : (rank (⊤ : Flat ℒ) : ℕ∞) = ((r + 1 : ℕ) : ℕ∞) := by
    rw [coe_rank (height_top_ne hd), h]; push_cast; rfl
  exact_mod_cast h'

theorem height_eq_of_rank (hd : HasProjDim ℒ r) {x : Flat ℒ} {k : ℕ} (h : rank x = k) :
    height x = k := by
  rw [← coe_rank (height_ne_top' hd x), h]

theorem exists_pt_of_rank_one (hd : HasProjDim ℒ r) {S : Flat ℒ} (h : rank S = 1) :
    ∃ a, S = pt ℒ a :=
  height_eq_one_iff.1 (by rw [height_eq_of_rank hd h]; rfl)

/-- A flat of rank `r` is a hyperplane (a coatom). -/
theorem isCoatom_of_rank (hP : IsProjectiveSpace ℒ) (hd : HasProjDim ℒ r) {H : Flat ℒ}
    (h : rank H = r) : IsCoatom H := by
  have := isModularLattice hP
  have hlt : H < ⊤ := by
    refine lt_top_iff_ne_top.2 fun he => ?_
    rw [he, rank_top hd] at h; omega
  exact (covBy_of_rank hlt (height_top_ne hd) (by rw [rank_top hd, h])).isCoatom

theorem rank_of_isCoatom (hP : IsProjectiveSpace ℒ) (hd : HasProjDim ℒ r) {H : Flat ℒ}
    (h : IsCoatom H) : rank H = r := by
  have := isModularLattice hP
  have := rank_covBy h.covBy_top (height_top_ne hd)
  rw [rank_top hd] at this; omega

/-- Above every line there is a plane, when the dimension is at least two. -/
theorem exists_plane_above (hP : IsProjectiveSpace ℒ) (hd : HasProjDim ℒ r) (hr : 2 ≤ r)
    {S : Flat ℒ} (hS : rank S = 2) : ∃ Q, S ≤ Q ∧ height Q = 3 := by
  have := isModularLattice hP
  have hlt : S < ⊤ := by
    refine lt_top_iff_ne_top.2 fun he => ?_
    rw [he, rank_top hd] at hS; omega
  obtain ⟨b, hb, -, hbS⟩ := exists_atom_le_not_le hlt
  refine ⟨S ⊔ b, le_sup_left, height_eq_of_rank hd ?_⟩
  rw [rank_sup_atom hb hbS (height_ne_top' hd _), hS]

/-- A point outside a hyperplane: its join with the hyperplane is everything. -/
theorem sup_eq_top_of_coatom {H a : Flat ℒ} (hH : IsCoatom H) (ha : ¬ a ≤ H) : H ⊔ a = ⊤ :=
  (hH.le_iff.1 le_sup_left).resolve_right fun he => ha (he ▸ le_sup_right) |> fun h => h

section Coord

variable {n : ℕ} (f : Fin n → Flat ℒ)

/-- The coordinate flat of a set `I` of indices: the join of the points `f i`, `i ∈ I`. -/
def cflat (I : Finset (Fin n)) : Flat ℒ := ⨆ i ∈ I, f i

variable {f}

theorem le_cflat {I : Finset (Fin n)} {i : Fin n} (hi : i ∈ I) : f i ≤ cflat f I :=
  le_biSup f hi

theorem cflat_mono {I J : Finset (Fin n)} (h : I ⊆ J) : cflat f I ≤ cflat f J :=
  biSup_mono fun _ hi => h hi

@[simp] theorem cflat_empty : cflat f ∅ = ⊥ := by simp [cflat]

theorem cflat_insert (i : Fin n) (I : Finset (Fin n)) :
    cflat f (insert i I) = f i ⊔ cflat f I := by
  simp only [cflat]; rw [Finset.iSup_insert]

theorem cflat_union (I J : Finset (Fin n)) : cflat f (I ∪ J) = cflat f I ⊔ cflat f J := by
  simp only [cflat]; rw [Finset.iSup_union]

theorem cflat_singleton (i : Fin n) : cflat f {i} = f i := by simp [cflat]

theorem cflat_pair (i j : Fin n) : cflat f {i, j} = f i ⊔ f j := by
  rw [cflat_insert, cflat_singleton]

variable (hat : ∀ i, IsAtom (f i)) (hi : iSupIndep f)
include hat hi

theorem not_le_cflat {I : Finset (Fin n)} {i : Fin n} (hiI : i ∉ I) : ¬ f i ≤ cflat f I := by
  intro hle
  have hdis : Disjoint (f i) (⨆ j ∈ (I : Set (Fin n)), f j) := hi.disjoint_biSup (by simpa using hiI)
  have : f i ≤ ⨆ j ∈ (I : Set (Fin n)), f j := by simpa [cflat] using hle
  exact (hat i).1 (disjoint_self.1 (hdis.mono_right this))

theorem cflat_le_iff {I J : Finset (Fin n)} : cflat f I ≤ cflat f J ↔ I ⊆ J := by
  refine ⟨fun h i hiI => ?_, cflat_mono⟩
  by_contra hiJ
  exact not_le_cflat hat hi hiJ ((le_cflat hiI).trans h)

theorem rank_cflat (hP : IsProjectiveSpace ℒ) (hd : HasProjDim ℒ r) (I : Finset (Fin n)) :
    rank (cflat f I) = I.card := by
  have := isModularLattice hP
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I haI ih =>
    rw [cflat_insert, sup_comm, rank_sup_atom (hat a) (not_le_cflat hat hi haI)
      (height_ne_top' hd _), ih, Finset.card_insert_of_notMem haI]

theorem cflat_inf (hP : IsProjectiveSpace ℒ) (hd : HasProjDim ℒ r) (I J : Finset (Fin n)) :
    cflat f I ⊓ cflat f J = cflat f (I ∩ J) := by
  have := isModularLattice hP
  have hle : cflat f (I ∩ J) ≤ cflat f I ⊓ cflat f J :=
    le_inf (cflat_mono Finset.inter_subset_left) (cflat_mono Finset.inter_subset_right)
  symm
  refine eq_of_le_of_rank_eq hle (height_ne_top' hd _) ?_
  have h1 := rankFormula (cflat f I) (cflat f J) (height_ne_top' hd _)
  rw [← cflat_union, rank_cflat hat hi hP hd, rank_cflat hat hi hP hd,
    rank_cflat hat hi hP hd] at h1
  rw [rank_cflat hat hi hP hd]
  have := Finset.card_union_add_card_inter I J
  omega

theorem cflat_univ (hP : IsProjectiveSpace ℒ) (hd : HasProjDim ℒ r) (hn : n = r + 1) :
    cflat f Finset.univ = ⊤ := by
  have := isModularLattice hP
  have h := basisJoin_fin (height_top_ne hd) f hat hi (by rw [rank_top hd, hn])
  simpa [cflat] using h

/-- The coordinate hyperplane opposite `f i` is a hyperplane. -/
theorem isCoatom_cflat_erase (hP : IsProjectiveSpace ℒ) (hd : HasProjDim ℒ r) (hn : n = r + 1)
    (i : Fin n) : IsCoatom (cflat f (Finset.univ.erase i)) := by
  apply isCoatom_of_rank hP hd
  rw [rank_cflat hat hi hP hd, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, hn]; rfl

end Coord

end Lattice

section Faces

variable {N : ℕ} {K : Set (U N)} {P : Type} {ℒ : Set (Set P)} (hf : Flat ℒ ≃o Face K)

/-- The extreme point `x` of the point flat of `a` lies in the face of a flat exactly when `a`
lies in the flat. -/
theorem mem_face_iff {a : P} {x : U N} (hx : (hf (pt ℒ a)).1 = {x}) (A : Flat ℒ) :
    x ∈ (hf A).1 ↔ a ∈ (A : Set P) := by
  rw [← singleton_subset_iff, ← hx, coe_le_coe_iff hf, pt_le_iff]

theorem mem_face_iff_le {a : P} {x : U N} (hx : (hf (pt ℒ a)).1 = {x}) (A : Flat ℒ) :
    x ∈ (hf A).1 ↔ pt ℒ a ≤ A := by
  rw [mem_face_iff hf hx, pt_le_iff]

theorem vertex_extreme {a : P} {x : U N} (hx : (hf (pt ℒ a)).1 = {x}) :
    x ∈ K.extremePoints ℝ := by
  have h := (hf (pt ℒ a)).2.2
  rw [hx] at h
  exact isExtreme_singleton.1 h

theorem exists_vertex (hKc : IsCompact K) (a : P) : ∃ x, (hf (pt ℒ a)).1 = {x} := by
  obtain ⟨x, -, hx⟩ := exists_extreme_of_isAtom hf hKc (isAtom_pt a)
  exact ⟨x, hx⟩

theorem face_convex (A : Flat ℒ) : Convex ℝ (hf A).1 := (hf A).2.1

theorem face_compact (hKc : IsCompact K) (A : Flat ℒ) : IsCompact (hf A).1 :=
  hKc.of_isClosed_subset
    (ProjectiveFaces.Faces.isClosed_face hKc.isClosed (hf A).2.2 (hf A).2.1)
    (hf A).2.2.subset

theorem face_subset (A : Flat ℒ) : (hf A).1 ⊆ K := (hf A).2.2.subset

/-- A line below a plane gives a line face of the plane face. -/
theorem isLineFace_of_le {Q S : Flat ℒ} (hQ : height Q = 3) (hSQ : S ≤ Q) (hS2 : rank S = 2) :
    IsLineFace (hf Q).1 (hf S).1 := by
  refine ⟨(isFaceOf_iff (hf Q)).2 ⟨(hf S).2, (coe_le_coe_iff hf).2 hSQ⟩, ?_, ?_, ?_⟩
  · rw [nonempty_iff_ne_empty, Ne, coe_eq_empty_iff hf]
    rintro rfl; rw [ProjectiveFaces.Incidence.rank_bot] at hS2; omega
  · intro he
    have := (coe_inj_iff hf).1 he
    rw [this, rank_plane hQ] at hS2; omega
  · intro G hG hsub
    obtain ⟨hGf, hGQ⟩ := (isFaceOf_iff (hf Q)).1 hG
    have hT : (hf (hf.symm ⟨G, hGf⟩)).1 = G := by simp
    rw [← hT] at hsub hGQ
    rcases max_of_rank_two hQ hS2 ((coe_le_coe_iff hf).1 hsub) ((coe_le_coe_iff hf).1 hGQ)
      with h | h
    · left; rw [← hT, h]
    · right; rw [← hT, h]

/-- The extreme point of a point of a flat is an extreme point of the face of the flat. -/
theorem extreme_of_le {a : P} {x : U N} (hx : (hf (pt ℒ a)).1 = {x}) {A : Flat ℒ}
    (ha : a ∈ (A : Set P)) : x ∈ (hf A).1.extremePoints ℝ := by
  have hG : IsFaceOf (hf A).1 {x} :=
    (isFaceOf_iff (hf A)).2 ⟨hx ▸ (hf (pt ℒ a)).2, hx ▸ (coe_le_coe_iff hf).2 (pt_le_iff.2 ha)⟩
  exact isExtreme_singleton.1 hG.2

/-- **Every line face is smooth at each of its extreme points** (Proposition 3.5 applied in a
plane face through the line; projective dimension at least two). -/
theorem smoothAt_vertex (hP : IsProjectiveSpace ℒ) (hKc : IsCompact K) {r : ℕ}
    (hd : HasProjDim ℒ r) (hr : 2 ≤ r) {S : Flat ℒ} (hS : rank S = 2) {a : P}
    (ha : a ∈ (S : Set P)) {x : U N} (hx : (hf (pt ℒ a)).1 = {x}) : SmoothAt (hf S).1 x := by
  obtain ⟨Q, hSQ, hQ⟩ := exists_plane_above hP hd hr hS
  have hPQ := planeRestriction hP hKc hf hQ
  have hL := isLineFace_of_le hf hQ hSQ hS
  have hxS : x ∈ (hf S).1 := (mem_face_iff hf hx S).2 ha
  have hxQ : x ∈ (hf Q).1.extremePoints ℝ := extreme_of_le hf hx (hSQ ha)
  exact ProjectiveFaces.AllCentres.smoothOnAllLines (face_compact hf hKc Q) (face_convex hf Q)
    hPQ hL ⟨hxS, hxQ⟩

end Faces

section Exposing

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `g` is an exposing functional of the face `F` of `K` (Lemma 2.1): it is nonnegative on the
lifted cone `C` of `K` and vanishes on `C` exactly along the lifted cone of `F`. -/
def IsExposing (K F : Set V) (g : ℝ × V →ₗ[ℝ] ℝ) : Prop :=
  (∀ z ∈ liftCone K, 0 ≤ g z) ∧ ∀ z : ℝ × V, (z ∈ liftCone K ∧ g z = 0 ↔ z ∈ liftCone F)

theorem IsExposing.zero_span {K F : Set V} {g : ℝ × V →ₗ[ℝ] ℝ} (hg : IsExposing K F g)
    {z : ℝ × V} (hz : z ∈ spanLift F) : g z = 0 := by
  have : spanLift F ≤ LinearMap.ker g := by
    show Submodule.span ℝ (liftPt '' F) ≤ _
    rw [← span_liftCone, Submodule.span_le]
    intro w hw
    exact ((hg.2 w).2 hw).2
  exact this hz

theorem IsExposing.nonneg {K F : Set V} {g : ℝ × V →ₗ[ℝ] ℝ} (hg : IsExposing K F g)
    {x : V} (hx : x ∈ K) : 0 ≤ g (liftPt x) :=
  hg.1 _ (liftPt_mem_liftCone hx)

theorem IsExposing.pos {K F : Set V} {g : ℝ × V →ₗ[ℝ] ℝ} (hg : IsExposing K F g)
    (hFc : Convex ℝ F) {x : V} (hx : x ∈ K) (hxF : x ∉ F) : 0 < g (liftPt x) := by
  refine lt_of_le_of_ne (hg.nonneg hx) fun h0 => hxF ?_
  have h : liftPt x ∈ liftCone F := (hg.2 _).1 ⟨liftPt_mem_liftCone hx, h0.symm⟩
  have : x ∈ liftPt ⁻¹' (liftCone F : Set (ℝ × V)) := h
  rwa [slice hFc] at this

theorem IsExposing.zero_of_mem {K F : Set V} {g : ℝ × V →ₗ[ℝ] ℝ} (hg : IsExposing K F g)
    {x : V} (hx : x ∈ F) : g (liftPt x) = 0 :=
  hg.zero_span (Submodule.subset_span (mem_image_of_mem _ hx))

/-- **Two functionals vanishing at a smooth point are proportional.** If `t` is a smooth point of
`L` and `f₁`, `f₂` are linear functionals on `ℝ × V`, nonnegative on the lift of `L` and vanishing
at `(1, t)`, then `f₁ y · f₂ z = f₂ y · f₁ z` for all `y, z` in the lifted span `E_L`. -/
theorem cross_of_smooth [FiniteDimensional ℝ V] {L : Set V} {t : V} (hs : SmoothAt L t) {f₁ f₂ : ℝ × V →ₗ[ℝ] ℝ}
    (h₁ : ∀ x ∈ L, 0 ≤ f₁ (liftPt x)) (h₁t : f₁ (liftPt t) = 0)
    (h₂ : ∀ x ∈ L, 0 ≤ f₂ (liftPt x)) (h₂t : f₂ (liftPt t) = 0) {y z : ℝ × V}
    (hy : y ∈ spanLift L) (hz : z ∈ spanLift L) : f₁ y * f₂ z = f₂ y * f₁ z := by
  obtain ⟨f, hf⟩ := hs.2.1
  have hT := isTangentSpan_tangentSpan hs hf
  set T := tangentSpan L t f
  by_cases hw : ∃ w ∈ spanLift L, f₁ w ≠ 0
  · obtain ⟨w, hwL, hw0⟩ := hw
    have hM := ProjectiveFaces.Triangle.finrank_inf_ker_add_one (spanLift L) f₁ hwL hw0
    have hTM : T ≤ spanLift L ⊓ LinearMap.ker f₁ :=
      le_inf hT.2.1 fun v hv => hT.2.2.2 f₁ h₁ h₁t v hv
    have hTeq : T = spanLift L ⊓ LinearMap.ker f₁ :=
      Submodule.eq_of_le_of_finrank_eq hTM (by have := hT.2.2.1; omega)
    have key : ∀ u ∈ spanLift L, f₂ u * f₁ w = f₁ u * f₂ w := by
      intro u hu
      have hmem : f₁ w • u - f₁ u • w ∈ T := by
        rw [hTeq]
        refine ⟨Submodule.sub_mem _ (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hwL), ?_⟩
        show f₁ (f₁ w • u - f₁ u • w) = 0
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
      have := hT.2.2.2 f₂ h₂ h₂t _ hmem
      simp only [map_sub, map_smul, smul_eq_mul] at this
      linarith
    have ky := key y hy
    have kz := key z hz
    have : (f₁ y * f₂ z - f₂ y * f₁ z) * f₁ w = 0 := by
      have e : (f₁ y * f₂ z - f₂ y * f₁ z) * f₁ w = f₁ y * (f₂ z * f₁ w) - f₁ z * (f₂ y * f₁ w) := by
        ring
      rw [e, ky, kz]; ring
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hw0
  · push Not at hw
    rw [hw y hy, hw z hz]; ring

/-- The lifted span of a compact convex set is spanned by the lifts of its extreme points. -/
theorem spanLift_le_ext [FiniteDimensional ℝ V] {K : Set V} (hKc : IsCompact K) (hcv : Convex ℝ K) :
    spanLift K ≤ Submodule.span ℝ (liftPt '' K.extremePoints ℝ) := by
  set W := Submodule.span ℝ (liftPt '' K.extremePoints ℝ)
  have hconv : Convex ℝ {x : V | liftPt x ∈ W} := by
    intro x hx y hy a b ha hb hab
    have e : liftPt (a • x + b • y) = a • liftPt x + b • liftPt y := by
      simp only [liftPt, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, hab]
    simp only [Set.mem_ofPred_eq, e]
    exact W.add_mem (W.smul_mem a hx) (W.smul_mem b hy)
  have hsub : K ⊆ {x : V | liftPt x ∈ W} := by
    rw [← ProjectiveFaces.Hull.exactExt hKc hcv]
    exact convexHull_min (fun x hx => Submodule.subset_span (mem_image_of_mem _ hx)) hconv
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact hsub hx

end Exposing

end ProjectiveFaces.Frame
