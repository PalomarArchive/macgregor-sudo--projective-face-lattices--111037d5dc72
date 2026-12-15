module

public import ProjectiveFaces.Pyramid.Strict
public import ProjectiveFaces.Faces.Basic

/-!
# Thick lines or a pyramid

Let `K` be a compact convex set satisfying `LineAxioms K`. By strictness of the maximal faces
(`lineFace_frontier_subset`), the nonempty proper faces of `K` are extreme points and maximal
proper faces. Hence:

* if every maximal proper face contains at least three extreme points, the faces of `K` form a
  projective plane (`planeFaces_of_thick`);
* otherwise some maximal face `pq` has exactly the two extreme points `p, q`, and `K` is a pyramid
  with apex `p` or `q` over a maximal proper face, which is a strictly convex body
  (`thickOrApex_of_lineAxioms`).

For a third extreme point `s`, every maximal face through `s` meets `pq` in `p` or `q`, so every
extreme point lies in `ps ∪ qs`, and at most one of `ps, qs` has a third extreme point.
-/

@[expose] public section

open Set Module

namespace ProjectiveFaces.Pyramid

open ProjectiveFaces.Incidence (IsFaceOf IsPointFace IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

/-- A point of `A ∩ B = {m}` is `m`. -/
theorem mem_inter_singleton {α : Type*} {A B : Set α} {m x : α} (h : A ∩ B = {m}) (hxA : x ∈ A)
    (hxB : x ∈ B) : x = m := by
  have : x ∈ A ∩ B := ⟨hxA, hxB⟩
  rw [h] at this
  exact this

omit [FiniteDimensional ℝ V] in
/-- A nonempty convex set of extreme points of `K` is a single point. -/
theorem eq_singleton_of_subset_extremePoints {F : Set V} (hFc : Convex ℝ F)
    (hFM : F ⊆ K.extremePoints ℝ) {p : V} (hp : p ∈ F) : F = {p} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨hp, fun x hx => ?_⟩
  by_contra hxp
  have hm : (1 / 2 : ℝ) • (x + p) ∈ F :=
    hFc.openSegment_subset hx hp (half_add_mem_openSegment x p)
  exact not_mem_extremePoints_of_openSegment (extremePoints_subset (hFM hx))
    (extremePoints_subset (hFM hp)) hxp (half_add_mem_openSegment x p) (hFM hm)

/-- Under `LineAxioms`, a nonempty proper face of `K` is a point face or a maximal proper face. -/
theorem face_point_or_line (hK : IsCompact K) (hcv : Convex ℝ K) (hA : LineAxioms K)
    {F : Set V} (hF : IsFaceOf K F) (hne : F.Nonempty) (hFK : F ≠ K) :
    IsPointFace K F ∨ IsLineFace K F := by
  obtain ⟨L, hLc, hLe, hLK, hFL, hLne, hmax⟩ :=
    ProjectiveFaces.Faces.exists_nonempty_maximal_face hK hA.one_le_finrank hF.2 hF.1 hFK
  have hL : IsLineFace K L := ⟨⟨hLc, hLe⟩, hLne, hLK, fun G hG hLG => hmax G hG.1 hG.2 hLG⟩
  by_cases hFLeq : F = L
  · exact Or.inr (hFLeq ▸ hL)
  · left
    have hFe : IsExtreme ℝ L F := (ProjectiveFaces.Faces.subfaceInterval hLe hFL).mp hF.2
    have hsub : F ⊆ K.extremePoints ℝ := fun x hx =>
      lineFace_frontier_subset hK hcv hA hL
        (ProjectiveFaces.Faces.face_subset_intrinsicFrontier hFe hFLeq hx)
    obtain ⟨p, hp⟩ := hne
    exact ⟨hF, p, eq_singleton_of_subset_extremePoints hF.1 hsub hp⟩

/-- Three distinct extreme points of `K` on `L`. -/
def ThreePoints (K L : Set V) : Prop :=
  ∃ a b c, a ∈ K.extremePoints ℝ ∧ b ∈ K.extremePoints ℝ ∧ c ∈ K.extremePoints ℝ ∧
    a ∈ L ∧ b ∈ L ∧ c ∈ L ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- Under `LineAxioms`, if every maximal proper face has three extreme points then the faces of
`K` form a projective plane. -/
theorem planeFaces_of_thick (hK : IsCompact K) (hcv : Convex ℝ K) (hA : LineAxioms K)
    (hthick : ∀ L, IsLineFace K L → ThreePoints K L) : PlaneFaces K := by
  refine ⟨fun F hF hne hFK => face_point_or_line hK hcv hA hF hne hFK, ?_, ?_, hthick, ?_⟩
  · intro p hp q hq hpq
    obtain ⟨L, hL, hpL, hqL⟩ := hA.join p hp q hq hpq
    exact ⟨L, ⟨hL, hpL, hqL⟩, fun L' hL' =>
      hA.eq_of_mem hL'.1 hL hpq hL'.2.1 hpL hL'.2.2 hqL⟩
  · intro L L' hL hL' hne
    obtain ⟨hLL, hmM⟩ := meet_spec hA hL hL' hne
    have hm : meet L L' ∈ L ∩ L' := by rw [hLL]; exact mem_singleton _
    refine ⟨meet L L', ⟨hmM, hm.1, hm.2⟩, fun p hp => ?_⟩
    have : p ∈ L ∩ L' := ⟨hp.2.1, hp.2.2⟩
    rw [hLL] at this
    exact this
  · obtain ⟨p, hp, q, hq, hpq⟩ := hA.two_points
    obtain ⟨L, hL, hpL, -⟩ := hA.join p hp q hq hpq
    obtain ⟨s, hs, hsL⟩ := lf_exists_extremePoint_not_mem hL hK hcv
    have hps : p ≠ s := fun e => hsL (e ▸ hpL)
    obtain ⟨L', hL', -, hsL'⟩ := hA.join p hp s hs hps
    exact ⟨L, L', hL, hL', fun e => hsL (e ▸ hsL')⟩

/-- Assemble a pyramid: if every extreme point of `K` is `a` or lies on the maximal proper face
`B`, and `a ∉ B` is extreme, then `K` is the pyramid over `B` with apex `a`. -/
theorem pyramid_of_cover (hK : IsCompact K) (hcv : Convex ℝ K) {B : Set V} {a : V}
    (hB : IsLineFace K B) (ha : a ∈ K.extremePoints ℝ) (haB : a ∉ B)
    (hcover : K.extremePoints ℝ ⊆ insert a B) : IsPyramid K B a := by
  refine ⟨fun haff => haB ?_, ?_⟩
  · have hcut := ProjectiveFaces.Faces.faceSpanCut (lf_isExtreme hB) (lf_convex hB)
      (lf_nonempty hB)
    rw [hcut]
    exact ⟨extremePoints_subset ha, haff⟩
  · apply le_antisymm
    · have := convexHull_mono (𝕜 := ℝ) hcover
      rwa [ProjectiveFaces.Hull.exactExt hK hcv] at this
    · refine convexHull_min ?_ hcv
      exact insert_subset (extremePoints_subset ha) (lf_subset hB)

/-- **Thick lines or an apex**, under `LineAxioms`: either every maximal proper face has three
extreme points, or `K` is the pyramid over a maximal proper face `B`, a strictly convex body, with
an extreme apex. -/
theorem thickOrApex_of_lineAxioms (hK : IsCompact K) (hcv : Convex ℝ K) (hA : LineAxioms K) :
    (∀ L, IsLineFace K L → ThreePoints K L) ∨
      ∃ B a, IsLineFace K B ∧ a ∈ K.extremePoints ℝ ∧ IsStrictBody B ∧ IsPyramid K B a := by
  classical
  by_cases hthick : ∀ L, IsLineFace K L → ThreePoints K L
  · exact Or.inl hthick
  right
  push Not at hthick
  obtain ⟨L0, hL0, hthin⟩ := hthick
  obtain ⟨p, ⟨hpL0, hp⟩, q, ⟨hqL0, hq⟩, hpq⟩ := hA.exists_two_of_isLineFace hK hcv hL0
  -- every extreme point of `L0` is `p` or `q`
  have honly : ∀ r ∈ K.extremePoints ℝ, r ∈ L0 → r = p ∨ r = q := by
    intro r hr hrL
    by_contra h
    push Not at h
    exact hthin ⟨p, q, r, hp, hq, hr, hpL0, hqL0, hrL, hpq, h.1.symm, h.2.symm⟩
  obtain ⟨s, hs, hsL0⟩ := lf_exists_extremePoint_not_mem hL0 hK hcv
  have hps : p ≠ s := fun e => hsL0 (e ▸ hpL0)
  have hqs : q ≠ s := fun e => hsL0 (e ▸ hqL0)
  obtain ⟨Lp, hLp, hpLp, hsLp⟩ := hA.join p hp s hs hps
  obtain ⟨Lq, hLq, hqLq, hsLq⟩ := hA.join q hq s hs hqs
  -- the point where a line face other than `L0` meets `L0` is `p` or `q`
  have hcross : ∀ L, IsLineFace K L → L ≠ L0 → ∃ m, L ∩ L0 = {m} ∧ (m = p ∨ m = q) := by
    intro L hL hne
    obtain ⟨hLL, hmM⟩ := meet_spec hA hL hL0 hne
    have hm : meet L L0 ∈ L ∩ L0 := by rw [hLL]; exact mem_singleton _
    exact ⟨meet L L0, hLL, honly _ hmM hm.2⟩
  have hpLq : p ∉ Lq := by
    intro hpLq'
    have hne : Lq ≠ L0 := fun e => hsL0 (e ▸ hsLq)
    obtain ⟨m, hm, -⟩ := hcross Lq hLq hne
    exact hpq ((mem_inter_singleton hm hpLq' hpL0).trans (mem_inter_singleton hm hqLq hqL0).symm)
  have hqLp : q ∉ Lp := by
    intro hqLp'
    have hne : Lp ≠ L0 := fun e => hsL0 (e ▸ hsLp)
    obtain ⟨m, hm, -⟩ := hcross Lp hLp hne
    exact hpq ((mem_inter_singleton hm hpLp hpL0).trans (mem_inter_singleton hm hqLp' hqL0).symm)
  have hLpq : Lp ≠ Lq := fun e => hpLq (e ▸ hpLp)
  have hLpLq : Lp ∩ Lq = {s} := by
    obtain ⟨hI, -⟩ := meet_spec hA hLp hLq hLpq
    rw [hI, mem_inter_singleton hI hsLp hsLq]
  -- every extreme point lies on `ps` or on `qs`
  have hcov : ∀ t ∈ K.extremePoints ℝ, t ∈ Lp ∨ t ∈ Lq := by
    intro t ht
    by_cases hts : t = s
    · exact Or.inl (hts ▸ hsLp)
    obtain ⟨Lt, hLt, hsLt, htLt⟩ := hA.join s hs t ht (Ne.symm hts)
    have hne : Lt ≠ L0 := fun e => hsL0 (e ▸ hsLt)
    obtain ⟨m, hm, hmpq⟩ := hcross Lt hLt hne
    have hmLt : m ∈ Lt := (hm.symm ▸ mem_singleton m : m ∈ Lt ∩ L0).1
    rcases hmpq with rfl | rfl
    · left
      rw [hA.eq_of_mem hLt hLp hps.symm hsLt hsLp hmLt hpLp] at htLt
      exact htLt
    · right
      rw [hA.eq_of_mem hLt hLq hqs.symm hsLt hsLq hmLt hqLq] at htLt
      exact htLt
  -- at most one of `ps`, `qs` has a third extreme point
  have hnotboth : ¬ ((∃ a ∈ K.extremePoints ℝ, a ∈ Lp ∧ a ≠ p ∧ a ≠ s) ∧
      (∃ b ∈ K.extremePoints ℝ, b ∈ Lq ∧ b ≠ q ∧ b ≠ s)) := by
    rintro ⟨⟨a, ha, haLp, hap, has⟩, ⟨b, hb, hbLq, hbq, hbs⟩⟩
    have hab : a ≠ b := by
      intro e
      exact has (mem_inter_singleton hLpLq haLp (e ▸ hbLq))
    obtain ⟨Lab, hLab, haLab, hbLab⟩ := hA.join a ha b hb hab
    have haL0 : a ∉ L0 := by
      intro h
      rcases honly a ha h with e | e
      · exact hap e
      · exact hqLp (e ▸ haLp)
    have hne : Lab ≠ L0 := fun e => haL0 (e ▸ haLab)
    obtain ⟨m, hm, hmpq⟩ := hcross Lab hLab hne
    have hmLab : m ∈ Lab := (hm.symm ▸ mem_singleton m : m ∈ Lab ∩ L0).1
    rcases hmpq with rfl | rfl
    · have e := hA.eq_of_mem hLab hLp hap haLab haLp hmLab hpLp
      exact hbs (mem_inter_singleton hLpLq (e ▸ hbLab) hbLq)
    · have e := hA.eq_of_mem hLab hLq hbq hbLab hbLq hmLab hqLq
      exact has (mem_inter_singleton hLpLq haLp (e ▸ haLab))
  rw [not_and_or] at hnotboth
  rcases hnotboth with h | h
  · -- apex `p`, base `qs`
    refine ⟨Lq, p, hLq, hp, lineFace_isStrictBody hK hcv hA hLq,
      pyramid_of_cover hK hcv hLq hp hpLq ?_⟩
    intro t ht
    rcases hcov t ht with htp | htq
    · by_cases htp' : t = p
      · exact Or.inl htp'
      · by_cases hts : t = s
        · exact Or.inr (hts ▸ hsLq)
        · exact absurd ⟨t, ht, htp, htp', hts⟩ h
    · exact Or.inr htq
  · -- apex `q`, base `ps`
    refine ⟨Lp, q, hLp, hq, lineFace_isStrictBody hK hcv hA hLp,
      pyramid_of_cover hK hcv hLp hq hqLp ?_⟩
    intro t ht
    rcases hcov t ht with htp | htq
    · exact Or.inr htp
    · by_cases htq' : t = q
      · exact Or.inl htq'
      · by_cases hts : t = s
        · exact Or.inr (hts ▸ hsLp)
        · exact absurd ⟨t, ht, htq, htq', hts⟩ h

end ProjectiveFaces.Pyramid
