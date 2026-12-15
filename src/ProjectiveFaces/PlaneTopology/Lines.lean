module

public import ProjectiveFaces.PlaneTopology.Spheres
public import ProjectiveFaces.CompactLines
public import ProjectiveFaces.Topology.RelativeSphere
public import Mathlib.Analysis.Convex.Between

/-!
# Line faces of a projective plane of faces: spheres of one dimension

Let `K` be a compact convex set whose faces form a projective plane (`PlaneFaces K`). This file
proves:

* every line face has affine dimension at least two (it has three extreme points);
* the relative boundary of a line face `L` is the set of extreme points of `K` on `L`, and is
  homeomorphic to the unit sphere of dimension `dim L - 1`;
* the perspectivity from an extreme point `p`, sending an extreme point `x` of a line face `B`
  missing `p` to the meet of the line face `px` with a second line face `B'` missing `p`, is a
  homeomorphism between the two sets of extreme points;
* consequently all line faces have one common dimension `d + 1` with `d ≥ 1`.

These are parts of a theorem of Labardini-Fragoso, Neumann-Coto and Takane (D. Labardini-Fragoso,
M. Neumann-Coto, M. Takane, *Cones and convex bodies with modular face lattices*, Proc. Amer. Math. Soc. 140 (2012),
4337–4350, Lemmas 4–5 and the proof of Theorem 1).
-/

@[expose] public section

namespace ProjectiveFaces.PlaneTopology

open Set Module Metric _root_.Topology TopologicalSpace
open ProjectiveFaces.Incidence (IsFaceOf IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

/-- A point strictly between two other points of `K` is not an extreme point. -/
theorem not_mem_extremePoints_of_wbtw {x y z : V} (hx : x ∈ K) (hz : z ∈ K)
    (hy : y ∈ K.extremePoints ℝ) (h : Wbtw ℝ x y z) (hxy : x ≠ y) (hyz : y ≠ z) : False := by
  have hseg : y ∈ segment ℝ x z := mem_segment_iff_wbtw.mpr h
  have hxz : x ≠ z := by
    rintro rfl
    rw [segment_same] at hseg
    exact hxy hseg.symm
  have hopen : y ∈ openSegment ℝ x z := mem_openSegment_of_ne_left_right hxy hyz.symm hseg
  exact hxy ((mem_extremePoints.mp hy).2 x hx z hz hopen).1

/-- Of three distinct points and two further points, one of the three differs from both. -/
theorem exists_ne_ne_of_three {a b c u w : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ g, (g = a ∨ g = b ∨ g = c) ∧ g ≠ u ∧ g ≠ w := by
  by_contra h
  have key : ∀ g, (g = a ∨ g = b ∨ g = c) → g = u ∨ g = w := by
    intro g hg
    by_cases hgu : g = u
    · exact Or.inl hgu
    · by_contra hgw
      exact h ⟨g, hg, hgu, fun e => hgw (Or.inr e)⟩
  rcases key a (Or.inl rfl) with ha | ha <;> rcases key b (Or.inr (Or.inl rfl)) with hb | hb <;>
    rcases key c (Or.inr (Or.inr rfl)) with hc | hc
  · exact hab (ha.trans hb.symm)
  · exact hab (ha.trans hb.symm)
  · exact hac (ha.trans hc.symm)
  · exact hbc (hb.trans hc.symm)
  · exact hbc (hb.trans hc.symm)
  · exact hac (ha.trans hc.symm)
  · exact hab (ha.trans hb.symm)
  · exact hab (ha.trans hb.symm)

section Plane

variable (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
include hK hcv hP

/-- The extreme points of a line face are the extreme points of `K` on it, and they form its
relative boundary. -/
theorem lineFace_frontier {L : Set V} (hL : IsLineFace K L) :
    intrinsicFrontier ℝ L = L ∩ K.extremePoints ℝ ∧ L.extremePoints ℝ = L ∩ K.extremePoints ℝ := by
  obtain ⟨-, h2, -⟩ := strictLines hK hcv hP
  obtain ⟨-, -, -, h4, h5⟩ := h2 L hL
  exact ⟨h5.trans h4, h4⟩

/-- Every line face has affine dimension at least two. -/
theorem two_le_finrank_lineFace {L : Set V} (hL : IsLineFace K L) :
    2 ≤ finrank ℝ (vectorSpan ℝ L) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, b, c, ha, hb, hc, haL, hbL, hcL, hab, hac, hbc⟩ := hP.2.2.2.1 L hL
  have hcol : Collinear ℝ L := (collinear_iff_finrank_le_one).mpr (by omega)
  have hcol3 : Collinear ℝ {a, b, c} := hcol.subset (by
    intro x hx
    rcases hx with rfl | rfl | rfl <;> assumption)
  have haK := lf_subset hL haL
  have hbK := lf_subset hL hbL
  have hcK := lf_subset hL hcL
  rcases hcol3.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact not_mem_extremePoints_of_wbtw haK hcK hb h hab hbc
  · exact not_mem_extremePoints_of_wbtw hbK haK hc h hbc hac.symm
  · exact not_mem_extremePoints_of_wbtw hcK hbK ha h hac.symm hab

omit hcv hP in
/-- The relative boundary of a line face is homeomorphic to the unit sphere of `ℝ^{dim L}`. -/
theorem lineSphere {L : Set V} (hL : IsLineFace K L) :
    Nonempty (intrinsicFrontier ℝ L ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ (vectorSpan ℝ L)))) 1) := by
  obtain ⟨e⟩ := ProjectiveFaces.Topology.relativeSphere (lf_isCompact hL hK) (lf_convex hL)
  rw [direction_affineSpan] at e
  exact ⟨e⟩

omit [FiniteDimensional ℝ V] hK hcv in
/-- An extreme point of `K` on a line face `L` and a second line face `L'` through it differ
from `L` exactly when `L ≠ L'`; two distinct line faces meet in one extreme point. -/
theorem lineFace_inter {L L' : Set V} (hL : IsLineFace K L) (hL' : IsLineFace K L')
    (hne : L ≠ L') : L ∩ L' = {meet L L'} ∧ meet L L' ∈ K.extremePoints ℝ :=
  meet_spec hP.lineAxioms hL hL' hne

end Plane

/-! ### Perspectivities -/

/-- The perspectivity from `p` onto `B`: the meet of the line face joining `p` and `x` with `B`. -/
noncomputable def persp (K : Set V) (p : V) (B : Set V) (x : V) : V :=
  meet (join K p x : Set V) B

section Persp

variable (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
include hK hcv hP

omit hcv in
/-- For `x ≠ p` extreme and `B` a line face missing `p`, the perspectivity of `x` onto `B` is an
extreme point on `B` and on the line face `px`, other than `p`. -/
theorem persp_spec {p : V} (hp : p ∈ K.extremePoints ℝ) {B : Set V} (hB : IsLineFace K B)
    (hpB : p ∉ B) {x : V} (hx : x ∈ K.extremePoints ℝ) (hxp : x ≠ p) :
    persp K p B x ∈ B ∩ K.extremePoints ℝ ∧ persp K p B x ∈ (join K p x : Set V) ∧
      persp K p B x ≠ p := by
  have hA := hP.lineAxioms
  obtain ⟨hG, hpG, hxG⟩ := join_spec hK hA hp hx hxp.symm
  have hGB : (join K p x : Set V) ≠ B := fun h => hpB (h ▸ hpG)
  obtain ⟨hint, hm⟩ := meet_spec hA hG hB hGB
  have hmem : persp K p B x ∈ (join K p x : Set V) ∩ B := by
    rw [hint]; rfl
  exact ⟨⟨hmem.2, hm⟩, hmem.1, fun h => hpB (h ▸ hmem.2)⟩

omit hcv in
/-- The perspectivity onto `B` fixes the points of `B`. -/
theorem persp_self {p : V} (hp : p ∈ K.extremePoints ℝ) {B : Set V} (hB : IsLineFace K B)
    (hpB : p ∉ B) {x : V} (hx : x ∈ B ∩ K.extremePoints ℝ) : persp K p B x = x := by
  have hA := hP.lineAxioms
  have hxp : x ≠ p := fun h => hpB (h ▸ hx.1)
  obtain ⟨hG, hpG, hxG⟩ := join_spec hK hA hp hx.2 hxp.symm
  have hGB : (join K p x : Set V) ≠ B := fun h => hpB (h ▸ hpG)
  obtain ⟨hint, -⟩ := meet_spec hA hG hB hGB
  have : x ∈ (join K p x : Set V) ∩ B := ⟨hxG, hx.1⟩
  rw [hint] at this
  exact this.symm

omit hcv in
/-- Two perspectivities from the same centre are inverse to each other. -/
theorem persp_persp {p : V} (hp : p ∈ K.extremePoints ℝ) {B B' : Set V} (hB : IsLineFace K B)
    (hB' : IsLineFace K B') (hpB : p ∉ B) (hpB' : p ∉ B') {x : V}
    (hx : x ∈ B ∩ K.extremePoints ℝ) : persp K p B (persp K p B' x) = x := by
  have hA := hP.lineAxioms
  have hxp : x ≠ p := fun h => hpB (h ▸ hx.1)
  obtain ⟨⟨hyB', hy⟩, hyG, hyp⟩ := persp_spec hK hP hp hB' hpB' hx.2 hxp
  obtain ⟨hG, hpG, hxG⟩ := join_spec hK hA hp hx.2 hxp.symm
  have hj : (join K p x : Set V) = join K p (persp K p B' x) :=
    eq_join hK hA hp hy hyp.symm hG hpG hyG
  show meet (join K p (persp K p B' x) : Set V) B = x
  rw [← hj]
  have hGB : (join K p x : Set V) ≠ B := fun h => hpB (h ▸ hpG)
  obtain ⟨hint, -⟩ := meet_spec hA hG hB hGB
  have : x ∈ (join K p x : Set V) ∩ B := ⟨hxG, hx.1⟩
  rw [hint] at this
  exact this.symm

/-- The perspectivity from an extreme point `p` onto a line face `B` missing `p` is continuous on
the extreme points other than `p`. -/
theorem persp_continuousOn {p : V} (hp : p ∈ K.extremePoints ℝ) {B : Set V}
    (hB : IsLineFace K B) (hpB : p ∉ B) :
    ContinuousOn (persp K p B) (K.extremePoints ℝ \ {p}) := by
  have hA := hP.lineAxioms
  set C : NonemptyCompacts V := lf_toNC hB hK
  have hC : (C : Set V) = B := lf_coe_toNC hB hK
  have hj : ContinuousOn (fun x => join K p x) (K.extremePoints ℝ \ {p}) :=
    (joinContinuous hK hcv hA).comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx => ⟨hp, hx.1, fun h => hx.2 h.symm⟩)
  have hm := (meetContinuous hK hcv hA).comp (hj.prodMk continuousOn_const)
    (t := {x : NonemptyCompacts V × NonemptyCompacts V | IsLineFace K (x.1 : Set V) ∧
      IsLineFace K (x.2 : Set V) ∧ x.1 ≠ x.2}) (fun x hx => by
        have hxp : x ≠ p := fun h => hx.2 h
        obtain ⟨hG, hpG, -⟩ := join_spec hK hA hp hx.1 hxp.symm
        refine ⟨hG, by rw [hC]; exact hB, ?_⟩
        intro h
        apply hpB
        rw [← hC]
        have : (join K p x : Set V) = (C : Set V) := congrArg (fun D : NonemptyCompacts V => (D : Set V)) h
        rw [← this]
        exact hpG)
  refine hm.congr ?_
  intro x _
  simp [persp, hC, Function.comp]

/-- **Perspectivity.** For an extreme point `p` and line faces `B`, `B'` missing `p`, the
perspectivity `x ↦ (px) ∩ B'` is a homeomorphism from the extreme points on `B` onto the extreme
points on `B'`. -/
theorem perspectivity {p : V} (hp : p ∈ K.extremePoints ℝ) {B B' : Set V} (hB : IsLineFace K B)
    (hB' : IsLineFace K B') (hpB : p ∉ B) (hpB' : p ∉ B') :
    ∃ e : (B ∩ K.extremePoints ℝ : Set V) ≃ₜ (B' ∩ K.extremePoints ℝ : Set V),
      ∀ x, (e x : V) = persp K p B' x := by
  have hne : ∀ {D : Set V}, p ∉ D → ∀ x ∈ D ∩ K.extremePoints ℝ, x ∈ K.extremePoints ℝ \ {p} :=
    fun hpD x hx => ⟨hx.2, fun h => hpD (h ▸ hx.1)⟩
  have hto : ∀ x ∈ B ∩ K.extremePoints ℝ, persp K p B' x ∈ B' ∩ K.extremePoints ℝ :=
    fun x hx => (persp_spec hK hP hp hB' hpB' hx.2 (hne hpB x hx).2).1
  have hinv : ∀ y ∈ B' ∩ K.extremePoints ℝ, persp K p B y ∈ B ∩ K.extremePoints ℝ :=
    fun y hy => (persp_spec hK hP hp hB hpB hy.2 (hne hpB' y hy).2).1
  let f : Equiv (B ∩ K.extremePoints ℝ : Set V) (B' ∩ K.extremePoints ℝ : Set V) :=
    { toFun := fun x => ⟨persp K p B' x, hto x x.2⟩
      invFun := fun y => ⟨persp K p B y, hinv y y.2⟩
      left_inv := fun x => Subtype.ext (persp_persp hK hP hp hB hB' hpB hpB' x.2)
      right_inv := fun y => Subtype.ext (persp_persp hK hP hp hB' hB hpB' hpB y.2) }
  refine ⟨⟨f, ?_, ?_⟩, fun x => rfl⟩
  · exact ((persp_continuousOn hK hcv hP hp hB' hpB').comp_continuous continuous_subtype_val
      (fun x => hne hpB x x.2)).subtype_mk _
  · exact ((persp_continuousOn hK hcv hP hp hB hpB).comp_continuous continuous_subtype_val
      (fun x => hne hpB' x x.2)).subtype_mk _

omit hcv in
/-- For two distinct line faces there is an extreme point on neither. -/
theorem exists_centre {L L' : Set V} (hL : IsLineFace K L) (hL' : IsLineFace K L')
    (hne : L ≠ L') : ∃ p ∈ K.extremePoints ℝ, p ∉ L ∧ p ∉ L' := by
  have hA := hP.lineAxioms
  obtain ⟨hint, -⟩ := meet_spec hA hL hL' hne
  -- a point of `L` off `L'`
  obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, ha₁L, ha₂L, ha₃L, h12, h13, h23⟩ := hP.2.2.2.1 L hL
  obtain ⟨a, haa, ham, -⟩ := exists_ne_ne_of_three (u := meet L L') (w := meet L L') h12 h13 h23
  have haM : a ∈ K.extremePoints ℝ := by rcases haa with rfl | rfl | rfl <;> assumption
  have haL : a ∈ L := by rcases haa with rfl | rfl | rfl <;> assumption
  have haL' : a ∉ L' := fun h => ham (by
    have : a ∈ L ∩ L' := ⟨haL, h⟩
    rw [hint] at this; exact this)
  obtain ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hb₁L, hb₂L, hb₃L, g12, g13, g23⟩ := hP.2.2.2.1 L' hL'
  obtain ⟨b, hbb, hbm, -⟩ := exists_ne_ne_of_three (u := meet L L') (w := meet L L') g12 g13 g23
  have hbM : b ∈ K.extremePoints ℝ := by rcases hbb with rfl | rfl | rfl <;> assumption
  have hbL' : b ∈ L' := by rcases hbb with rfl | rfl | rfl <;> assumption
  have hbL : b ∉ L := fun h => hbm (by
    have : b ∈ L ∩ L' := ⟨h, hbL'⟩
    rw [hint] at this; exact this)
  have hab : a ≠ b := fun h => hbL (h ▸ haL)
  obtain ⟨hG, haG, hbG⟩ := join_spec hK hA haM hbM hab
  obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hc₁G, hc₂G, hc₃G, k12, k13, k23⟩ :=
    hP.2.2.2.1 _ hG
  obtain ⟨c, hcc, hca, hcb⟩ := exists_ne_ne_of_three (u := a) (w := b) k12 k13 k23
  have hcM : c ∈ K.extremePoints ℝ := by rcases hcc with rfl | rfl | rfl <;> assumption
  have hcG : c ∈ (join K a b : Set V) := by rcases hcc with rfl | rfl | rfl <;> assumption
  refine ⟨c, hcM, ?_, ?_⟩
  · intro hcL
    have := LineAxioms.eq_of_mem hA hG hL hca hcG hcL haG haL
    exact hbL (this ▸ hbG)
  · intro hcL'
    have := LineAxioms.eq_of_mem hA hG hL' hcb hcG hcL' hbG hbL'
    exact haL' (this ▸ haG)

/-- **Common dimension.** All line faces have one affine dimension `d + 1`, with `d ≥ 1`; their
relative boundaries are spheres of dimension `d`. -/
theorem commonLineDim : ∃ d : ℕ, 1 ≤ d ∧ ∀ L, IsLineFace K L →
    finrank ℝ (vectorSpan ℝ L) = d + 1 := by
  obtain ⟨L₀, -, hL₀, -, -⟩ := hP.2.2.2.2
  obtain ⟨d, hd⟩ : ∃ d, finrank ℝ (vectorSpan ℝ L₀) = d + 1 :=
    ⟨finrank ℝ (vectorSpan ℝ L₀) - 1, by have := two_le_finrank_lineFace hK hcv hP hL₀; omega⟩
  refine ⟨d, by have := two_le_finrank_lineFace hK hcv hP hL₀; omega, fun L hL => ?_⟩
  by_cases hLL : L₀ = L
  · rw [← hLL, hd]
  obtain ⟨b, hb⟩ : ∃ b, finrank ℝ (vectorSpan ℝ L) = b + 1 :=
    ⟨finrank ℝ (vectorSpan ℝ L) - 1, by have := two_le_finrank_lineFace hK hcv hP hL; omega⟩
  obtain ⟨p, hp, hpL₀, hpL⟩ := exists_centre hK hP hL₀ hL hLL
  obtain ⟨e, -⟩ := perspectivity hK hcv hP hp hL₀ hL hpL₀ hpL
  obtain ⟨e₀⟩ := lineSphere hK hL₀
  obtain ⟨e₁⟩ := lineSphere hK hL
  rw [hd, (lineFace_frontier hK hcv hP hL₀).1] at e₀
  rw [hb, (lineFace_frontier hK hcv hP hL).1] at e₁
  rw [hb, sphereDim_eq e₀ (e.trans e₁)]

end Persp

end ProjectiveFaces.PlaneTopology
