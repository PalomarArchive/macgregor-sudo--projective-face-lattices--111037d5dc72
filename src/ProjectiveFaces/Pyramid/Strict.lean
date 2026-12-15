module

public import ProjectiveFaces.Pyramid.Defs
public import ProjectiveFaces.Pyramid.SphereDomain
public import ProjectiveFaces.CompactLines.Continuity

/-!
# The maximal proper faces are strictly convex

Let `K` be a compact convex set satisfying `LineAxioms K`: two distinct extreme points exist,
any two distinct extreme points lie in a common maximal proper face, and two distinct maximal
proper faces meet in a single point. Then the relative boundary of every maximal proper face `L`
consists of extreme points of `K` (`lineFace_frontier_subset`), so `L` is a strictly convex body
(`lineFace_isStrictBody`).

The proof is the open midpoint argument. Suppose a non-extreme point `y` lies in the relative
boundary of `L`. Choose a supporting functional `h` of `L` vanishing at `y` and an extreme point
`q ∈ L` with `h q > 0`, and a second maximal face `H` through `q`. On the set of non-extreme
relative boundary points of `K` outside `H` the map `x ↦ (x + z x)/2`, where `z x` is the point
where the unique maximal face through `x` meets `H`, is continuous and injective, so by invariance
of domain on the boundary sphere its image is relatively open. The image contains `(y + q)/2`,
where `h = h q / 2`, but points of `L` of the image satisfy `h ≥ h q / 2`, while points of `L`
just beyond `(y + q)/2` towards `y` have smaller `h`.
-/

@[expose] public section

open Set Module Filter TopologicalSpace
open _root_.Topology

namespace ProjectiveFaces.Pyramid

open ProjectiveFaces.Incidence (IsFaceOf IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A point of the open segment between two distinct points of `K` is not an extreme point. -/
theorem not_mem_extremePoints_of_openSegment {K : Set V} {a b c : V} (ha : a ∈ K) (hb : b ∈ K)
    (hab : a ≠ b) (hc : c ∈ openSegment ℝ a b) : c ∉ K.extremePoints ℝ := by
  intro hm
  obtain ⟨h1, h2⟩ := (mem_extremePoints.mp hm).2 a ha b hb hc
  exact hab (h1.trans h2.symm)

/-- The midpoint `(1/2)(a + b)` lies in the open segment between `a` and `b`. -/
theorem half_add_mem_openSegment (a b : V) : (1 / 2 : ℝ) • (a + b) ∈ openSegment ℝ a b :=
  ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [smul_add]⟩

variable [FiniteDimensional ℝ V] {K : Set V}

/-- **Strictness of the maximal faces.** Under `LineAxioms`, the relative boundary of every
maximal proper face of a compact convex set consists of extreme points of the set. -/
theorem lineFace_frontier_subset (hK : IsCompact K) (hcv : Convex ℝ K) (hA : LineAxioms K)
    {L : Set V} (hL : IsLineFace K L) : intrinsicFrontier ℝ L ⊆ K.extremePoints ℝ := by
  intro y hyF
  by_contra hyM
  set M := K.extremePoints ℝ with hMdef
  have hLc : IsCompact L := lf_isCompact hL hK
  have hyL : y ∈ L := by
    have := intrinsicFrontier_subset_intrinsicClosure hyF
    rwa [IsClosed.intrinsicClosure (hLc.isClosed.preimage continuous_subtype_val)] at this
  have hyI : y ∉ intrinsicInterior ℝ L := by
    rw [← intrinsicClosure_sdiff_intrinsicInterior] at hyF
    exact hyF.2
  obtain ⟨f, hfmin, z0, hz0L, hz0⟩ :=
    ProjectiveFaces.Faces.exists_support_of_not_mem_intrinsicInterior (lf_convex hL) hyL hyI
  -- an extreme point `q` of `L` where `f` exceeds `f y`
  obtain ⟨q, ⟨hqL, hqM⟩, hfq⟩ : ∃ q ∈ L ∩ M, f y < f q := by
    by_contra hcon
    push Not at hcon
    have hsub : L ∩ M ⊆ {z | f z ≤ f y} := fun z hz => hcon z hz
    have := convexHull_min hsub (convex_halfSpace_le f.isLinear (f y))
    rw [lf_convexHull_eq hL hK] at this
    exact absurd (this hz0L) (not_le.mpr hz0)
  have hyq : y ≠ q := fun e => hyM (e ▸ hqM)
  -- a second maximal face through `q`
  obtain ⟨H, hH, hqH, hHL⟩ := hA.exists_other_line hK hcv hL hqL hqM
  have hLH := meet_spec hA hL hH hHL.symm
  have hmLH : meet L H = q := by
    have : q ∈ L ∩ H := ⟨hqL, hqH⟩
    rw [hLH.1] at this
    exact this.symm
  have hyH : y ∉ H := by
    intro hyH
    have : y ∈ L ∩ H := ⟨hyL, hyH⟩
    rw [hLH.1, hmLH] at this
    exact hyq this
  -- the domain and the map
  have hMcl : IsClosed M := (compactExt hK hcv hA).1
  have hHcl : IsClosed H := (lf_isCompact hH hK).isClosed
  set Bd := intrinsicFrontier ℝ K with hBd
  set O : Set V := Mᶜ ∩ Hᶜ with hO
  set W : Set V := O ∩ Bd with hW
  set Lx : V → Set V := fun x => (containingLine K x : Set V) with hLxdef
  set z : V → V := fun x => meet (Lx x) H with hzdef
  set Fm : V → V := fun x => (1 / 2 : ℝ) • (x + z x) with hFmdef
  have hspec : ∀ x ∈ W, IsLineFace K (Lx x) ∧ x ∈ Lx x ∧
      ∀ L', IsLineFace K L' → x ∈ L' → L' = Lx x := fun x hx =>
    containingLine_spec hK hcv hA hx.2 hx.1.1
  have hLxH : ∀ x ∈ W, Lx x ≠ H := fun x hx e => hx.1.2 (e ▸ (hspec x hx).2.1)
  have hz : ∀ x ∈ W, Lx x ∩ H = {z x} ∧ z x ∈ M := fun x hx =>
    meet_spec hA (hspec x hx).1 hH (hLxH x hx)
  have hzLH : ∀ x ∈ W, z x ∈ Lx x ∧ z x ∈ H := fun x hx => by
    have : z x ∈ Lx x ∩ H := by rw [(hz x hx).1]; exact mem_singleton _
    exact this
  have hxz : ∀ x ∈ W, x ≠ z x := fun x hx e => hx.1.2 (e ▸ (hzLH x hx).2)
  have hFL : ∀ x ∈ W, Fm x ∈ Lx x := fun x hx =>
    (lf_convex (hspec x hx).1).openSegment_subset (hspec x hx).2.1 (hzLH x hx).1
      (half_add_mem_openSegment x (z x))
  have hFM : ∀ x ∈ W, Fm x ∉ M := fun x hx =>
    not_mem_extremePoints_of_openSegment (lf_subset (hspec x hx).1 (hspec x hx).2.1)
      (lf_subset (hspec x hx).1 (hzLH x hx).1) (hxz x hx) (half_add_mem_openSegment x (z x))
  have hFH : ∀ x ∈ W, Fm x ∉ H := by
    intro x hx h
    have h1 : Fm x ∈ Lx x ∩ H := ⟨hFL x hx, h⟩
    rw [(hz x hx).1, mem_singleton_iff] at h1
    apply hxz x hx
    have h2 : (2 : ℝ) • Fm x = (2 : ℝ) • z x := by rw [h1]
    simp only [hFmdef, smul_smul] at h2
    norm_num at h2
    rw [two_smul] at h2
    exact add_right_cancel h2
  have hFW : ∀ x ∈ W, Fm x ∈ W := fun x hx =>
    ⟨⟨hFM x hx, hFH x hx⟩, lf_subset_intrinsicFrontier (hspec x hx).1 (hFL x hx)⟩
  have hLF : ∀ x ∈ W, Lx (Fm x) = Lx x := fun x hx =>
    ((hspec (Fm x) (hFW x hx)).2.2 (Lx x) (hspec x hx).1 (hFL x hx)).symm
  have hzF : ∀ x ∈ W, z (Fm x) = z x := fun x hx => by
    simp only [hzdef]
    rw [hLF x hx]
  have hinv : ∀ x ∈ W, x = (2 : ℝ) • Fm x - z (Fm x) := fun x hx => by
    rw [hzF x hx]
    simp only [hFmdef, smul_smul]
    norm_num
  have hFi : InjOn Fm W := by
    intro a ha b hb hab
    rw [hinv a ha, hinv b hb, hab]
  -- continuity
  set Hnc := lf_toNC hH hK with hHnc
  have hHnc' : (Hnc : Set V) = H := rfl
  have hzc : ContinuousOn z W := by
    have hc1 : ContinuousOn (fun x => (containingLine K x, Hnc)) W :=
      ((containingLineContinuous hK hcv hA).mono
        (fun x (hx : x ∈ W) => (⟨hx.2, hx.1.1⟩ : x ∈ Bd \ M))).prodMk continuousOn_const
    have hmaps : MapsTo (fun x => (containingLine K x, Hnc)) W
        {p : NonemptyCompacts V × NonemptyCompacts V | IsLineFace K (p.1 : Set V) ∧
          IsLineFace K (p.2 : Set V) ∧ p.1 ≠ p.2} := by
      intro x hx
      refine ⟨(hspec x hx).1, hH, fun e => hLxH x hx ?_⟩
      exact congrArg (fun C : NonemptyCompacts V => (C : Set V)) e
    have hc2 := (meetContinuous hK hcv hA).comp hc1 hmaps
    exact hc2.congr (fun x _ => rfl)
  have hFc : ContinuousOn Fm W := continuousOn_const.smul (continuousOn_id.add hzc)
  -- invariance of domain at `y`
  have hyW : y ∈ W := ⟨⟨hyM, hyH⟩, lf_subset_intrinsicFrontier hL hyL⟩
  have hev := eventually_mem_image hK hcv (hMcl.isOpen_compl.inter hHcl.isOpen_compl) rfl
    hFc hFi (fun x hx => (hFW x hx).2) hyW
  have hLy : Lx y = L := ((hspec y hyW).2.2 L hL hyL).symm
  have hzy : z y = q := by simp only [hzdef]; rw [hLy, hmLH]
  have hFy : Fm y = (1 / 2 : ℝ) • (y + q) := by simp only [hFmdef]; rw [hzy]
  have hFyL : Fm y ∈ L := hLy ▸ hFL y hyW
  have hFyy : Fm y ≠ y := by
    intro e
    apply hyq
    have h2 : (2 : ℝ) • Fm y = (2 : ℝ) • y := by rw [e]
    rw [hFy, smul_smul] at h2
    norm_num at h2
    rw [two_smul] at h2
    exact (add_left_cancel h2).symm
  -- points of `L` beyond `Fm y` towards `y`
  set w : ℝ → V := fun t => Fm y + t • (y - Fm y) with hwdef
  have hwt : Tendsto w (𝓝[>] 0) (𝓝 (Fm y)) := by
    have hc : Continuous w := continuous_const.add (continuous_id.smul continuous_const)
    have := hc.tendsto 0
    simp only [hwdef, zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h01 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧ (w t ∈ Bd → w t ∈ Fm '' W) :=
    h01.and (hwt.eventually hev)
  obtain ⟨t, ⟨ht0, ht1⟩, htw⟩ := hev2.exists
  have hwseg : w t ∈ openSegment ℝ (Fm y) y :=
    ⟨1 - t, t, by linarith, ht0, by ring, by simp only [hwdef]; module⟩
  have hwL : w t ∈ L := (lf_convex hL).openSegment_subset hFyL hyL hwseg
  obtain ⟨x, hxW, hxw⟩ := htw (lf_subset_intrinsicFrontier hL hwL)
  have hwW : w t ∈ W := hxw ▸ hFW x hxW
  have hLw : Lx (w t) = L := ((hspec (w t) hwW).2.2 L hL hwL).symm
  have hLxx : Lx x = L := by rw [← hLF x hxW, hxw, hLw]
  have hxL : x ∈ L := hLxx ▸ (hspec x hxW).2.1
  have hzx : z x = q := by simp only [hzdef]; rw [hLxx, hmLH]
  have hwx : w t = (1 / 2 : ℝ) • (x + q) := by rw [← hxw, ← hzx]
  -- compare the values of `f`
  have hfx := hfmin x hxL
  have e1 : f (w t) = (1 / 2) * (f x + f q) := by rw [hwx, map_smul, map_add, smul_eq_mul]
  have e2 : f (w t) = (1 / 2) * (f y + f q) + t * (f y - (1 / 2) * (f y + f q)) := by
    simp only [hwdef, hFy, map_add, map_smul, map_sub, smul_eq_mul]
  nlinarith

/-- Under `LineAxioms`, every maximal proper face of a compact convex set is a strictly convex
body. -/
theorem lineFace_isStrictBody (hK : IsCompact K) (hcv : Convex ℝ K) (hA : LineAxioms K)
    {L : Set V} (hL : IsLineFace K L) : IsStrictBody L := by
  refine ⟨lf_isCompact hL hK, lf_convex hL, ?_, ?_⟩
  · obtain ⟨p, hp, q, hq, hpq⟩ := hA.exists_two_of_isLineFace hK hcv hL
    exact one_le_finrank_vectorSpan hp.1 hq.1 hpq
  · intro y hy
    have hyM := lineFace_frontier_subset hK hcv hA hL hy
    have hyL : y ∈ L := by
      have := intrinsicFrontier_subset_intrinsicClosure hy
      rwa [IsClosed.intrinsicClosure
        ((lf_isCompact hL hK).isClosed.preimage continuous_subtype_val)] at this
    exact inter_extremePoints_subset_extremePoints_of_subset (lf_subset hL) ⟨hyL, hyM⟩

end ProjectiveFaces.Pyramid
