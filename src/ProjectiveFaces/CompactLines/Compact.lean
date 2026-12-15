module

public import ProjectiveFaces.CompactLines.Axioms
public import ProjectiveFaces.CompactLines.Limits

/-!
# Compactness of the line faces and of the extreme points

Let `K` be a compact convex set in a finite-dimensional real normed space satisfying
`LineAxioms K` (in particular, any `K` whose faces form a projective plane). In the space
`NonemptyCompacts V` of nonempty compact subsets, with the Vietoris topology, which is that of the
Hausdorff metric (`TopologicalSpace.NonemptyCompacts.dist_eq`):

* `compactLines`: the line faces form a closed, hence compact, set;
* `compactExt`: the set of extreme points of `K` is closed, hence compact.

The proof of `compactLines` follows the proof of the pyramid proposition. A limit `C` of line
faces is a nonempty compact convex subset of the relative boundary of `K`. A supporting
hyperplane at a relative interior point of `C` puts `C` in some line face `L`. For each extreme
point `q` of `K` in `L` take a second line face `H` through `q`. It meets every member of the
sequence, so `H` meets `C`, necessarily at `q`. Hence `C` contains all extreme points of `L`, and
`C = L`. For `compactExt`, a limit `p` of extreme points lies on a limit `L` of line faces through
them and on a limit of the line faces joining them to a fixed extreme point outside `L`; these
two line faces meet in the face `{p}`.

The argument adapts D. Labardini-Fragoso, M. Neumann-Coto, M. Takane, *Cones and convex bodies with modular face lattices*, Lemmas 4–5.

This file also defines the join `join K p q`, the meet `meet L L'` and the containing line
`containingLine K x`, and proves that they have the intended values on their natural domains.
-/

@[expose] public section

namespace ProjectiveFaces.CompactLines

open Set Filter Topology TopologicalSpace Module
open ProjectiveFaces.Incidence (IsFaceOf IsLineFace PlaneFaces)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The line faces of `K` (nonempty maximal proper faces), as a subset of the space of nonempty
compact subsets of `V`. -/
def lineSet (K : Set V) : Set (NonemptyCompacts V) := {C | IsLineFace K (C : Set V)}

@[simp] theorem mem_lineSet {K : Set V} {C : NonemptyCompacts V} :
    C ∈ lineSet K ↔ IsLineFace K (C : Set V) := Iff.rfl

open Classical in
/-- The line face through `p` and `q`. On distinct extreme points of `K` it is the unique line
face containing both (`join_spec`, `eq_join`); otherwise it is a junk value. -/
noncomputable def join (K : Set V) (p q : V) : NonemptyCompacts V :=
  if h : ∃ C : NonemptyCompacts V, IsLineFace K (C : Set V) ∧ p ∈ C ∧ q ∈ C then h.choose
  else {p}

open Classical in
/-- A line face containing `x`. On relative boundary points of `K` that are not extreme it is the
unique line face containing `x` (`containingLine_spec`); on extreme points it is some line face
through `x`; otherwise it is a junk value. -/
noncomputable def containingLine (K : Set V) (x : V) : NonemptyCompacts V :=
  if h : ∃ C : NonemptyCompacts V, IsLineFace K (C : Set V) ∧ x ∈ C then h.choose else {x}

open Classical in
/-- A common point of `L` and `L'`. For two distinct line faces it is their only common point
(`meet_spec`); for disjoint sets it is the junk value `0`. -/
noncomputable def meet (L L' : Set V) : V :=
  if h : (L ∩ L').Nonempty then h.some else 0

section Specs

variable [FiniteDimensional ℝ V] {K : Set V}

theorem join_spec (hK : IsCompact K) (hA : LineAxioms K) {p q : V}
    (hp : p ∈ K.extremePoints ℝ) (hq : q ∈ K.extremePoints ℝ) (hpq : p ≠ q) :
    IsLineFace K (join K p q : Set V) ∧ p ∈ join K p q ∧ q ∈ join K p q := by
  have h : ∃ C : NonemptyCompacts V, IsLineFace K (C : Set V) ∧ p ∈ C ∧ q ∈ C := by
    obtain ⟨L, hL, hpL, hqL⟩ := hA.join p hp q hq hpq
    exact ⟨lf_toNC hL hK, hL, hpL, hqL⟩
  simp only [join, h, ↓reduceDIte]
  exact h.choose_spec

/-- The line face through two distinct extreme points is unique. -/
theorem eq_join (hK : IsCompact K) (hA : LineAxioms K) {p q : V}
    (hp : p ∈ K.extremePoints ℝ) (hq : q ∈ K.extremePoints ℝ) (hpq : p ≠ q) {L : Set V}
    (hL : IsLineFace K L) (hpL : p ∈ L) (hqL : q ∈ L) : L = join K p q := by
  obtain ⟨h1, h2, h3⟩ := join_spec hK hA hp hq hpq
  exact hA.eq_of_mem hL h1 hpq hpL h2 hqL h3

theorem containingLine_spec_of_exists (hK : IsCompact K) {x : V}
    (h : ∃ L, IsLineFace K L ∧ x ∈ L) :
    IsLineFace K (containingLine K x : Set V) ∧ x ∈ containingLine K x := by
  have h' : ∃ C : NonemptyCompacts V, IsLineFace K (C : Set V) ∧ x ∈ C := by
    obtain ⟨L, hL, hxL⟩ := h
    exact ⟨lf_toNC hL hK, hL, hxL⟩
  simp only [containingLine, h', ↓reduceDIte]
  exact h'.choose_spec

/-- A relative boundary point of `K` that is not extreme lies in exactly one line face, namely
`containingLine K x`. -/
theorem containingLine_spec (hK : IsCompact K) (hcv : Convex ℝ K) (hA : LineAxioms K) {x : V}
    (hx : x ∈ intrinsicFrontier ℝ K) (hxM : x ∉ K.extremePoints ℝ) :
    IsLineFace K (containingLine K x : Set V) ∧ x ∈ containingLine K x ∧
      ∀ L, IsLineFace K L → x ∈ L → L = containingLine K x := by
  obtain ⟨h1, h2⟩ :=
    containingLine_spec_of_exists hK (hA.exists_line_of_mem_intrinsicFrontier hK hcv hx)
  refine ⟨h1, h2, fun L hL hxL => ?_⟩
  by_contra hne
  obtain ⟨y, hy⟩ := hA.meet L _ hL h1 hne
  have hxy : x ∈ L ∩ (containingLine K x : Set V) := ⟨hxL, h2⟩
  rw [hy] at hxy
  rw [mem_singleton_iff.mp hxy] at hxM
  exact hxM (mem_extremePoints_of_inter_eq hL h1 hy)

omit [FiniteDimensional ℝ V] in
/-- Two distinct line faces meet exactly in `meet L L'`, an extreme point of `K`. -/
theorem meet_spec (hA : LineAxioms K) {L L' : Set V} (hL : IsLineFace K L)
    (hL' : IsLineFace K L') (hne : L ≠ L') :
    L ∩ L' = {meet L L'} ∧ meet L L' ∈ K.extremePoints ℝ := by
  obtain ⟨x, hx⟩ := hA.meet L L' hL hL' hne
  have hn : (L ∩ L').Nonempty := ⟨x, by rw [hx]; rfl⟩
  have hm : meet L L' = x := by
    simp only [meet, hn, ↓reduceDIte]
    exact (Set.eq_singleton_iff_unique_mem.mp hx).2 _ hn.some_mem
  rw [hm]
  exact ⟨hx, mem_extremePoints_of_inter_eq hL hL' hx⟩

end Specs

section Compactness

variable [FiniteDimensional ℝ V] {K : Set V}

/-- A limit of line faces along a nontrivial filter is a line face. -/
theorem isLineFace_of_tendsto (hK : IsCompact K) (hcv : Convex ℝ K) (hA : LineAxioms K)
    {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → NonemptyCompacts V} {C : NonemptyCompacts V}
    (hf : Tendsto f l (𝓝 C)) (hlines : ∀ᶠ a in l, IsLineFace K (f a : Set V)) :
    IsLineFace K (C : Set V) := by
  -- `C` is convex and lies in the relative boundary of `K`
  have hCcv : Convex ℝ (C : Set V) :=
    convex_of_tendsto hf (hlines.mono fun a h => lf_convex h)
  have hfrK : IsClosed (intrinsicFrontier ℝ K) :=
    isClosed_intrinsicFrontier (AffineSubspace.isClosed_of_finiteDimensional _)
  have hCfr : (C : Set V) ⊆ intrinsicFrontier ℝ K :=
    (NonemptyCompacts.isClosed_subsets_of_isClosed hfrK).mem_of_tendsto hf
      (hlines.mono fun a h => lf_subset_intrinsicFrontier h)
  have hCK : (C : Set V) ⊆ K :=
    (NonemptyCompacts.isClosed_subsets_of_isClosed hK.isClosed).mem_of_tendsto hf
      (hlines.mono fun a h => lf_subset h)
  -- a relative interior point of `C` and a proper face of `K` through it
  obtain ⟨y, hy⟩ := C.nonempty.intrinsicInterior hCcv
  have hyC : y ∈ (C : Set V) := intrinsicInterior_subset hy
  obtain ⟨F, hFc, hF, hyF, hFK⟩ :=
    ProjectiveFaces.Faces.exists_face_of_mem_intrinsicFrontier hcv (hCK hyC) (hCfr hyC)
  have hCF : (C : Set V) ⊆ F := by
    intro x hx
    obtain ⟨ε, hε, hw⟩ :=
      ProjectiveFaces.Faces.extend_past_intrinsicInterior hy (subset_affineSpan ℝ _ hx)
    exact (hF.2 (hCK hx) (hCK hw) hyF (ProjectiveFaces.Faces.mem_openSegment_extend hε))
  obtain ⟨L, hLc, hLe, hLK, hFL, hLne, hmax⟩ :=
    ProjectiveFaces.Faces.exists_nonempty_maximal_face hK hA.one_le_finrank hF hFc hFK
  have hL : IsLineFace K L := ⟨⟨hLc, hLe⟩, hLne, hLK, fun G hG hLG => hmax G hG.1 hG.2 hLG⟩
  have hCL : (C : Set V) ⊆ L := hCF.trans hFL
  -- every extreme point of `K` on `L` lies in `C`
  have hext : L ∩ K.extremePoints ℝ ⊆ C := by
    rintro q ⟨hqL, hq⟩
    obtain ⟨H, hH, hqH, hHL⟩ := hA.exists_other_line hK hcv hL hqL hq
    classical
    let z : ι → V := fun a => if h : ((f a : Set V) ∩ H).Nonempty then h.some else q
    have hzH : ∀ a, z a ∈ H := by
      intro a
      simp only [z]
      split_ifs with h
      · exact h.some_mem.2
      · exact hqH
    have hzf : ∀ᶠ a in l, z a ∈ f a := by
      filter_upwards [hlines] with a ha
      have h := hA.inter_nonempty ha hH
      simp only [z, h, ↓reduceDIte]
      exact h.some_mem.1
    obtain ⟨w, hwH, hw⟩ := (lf_isCompact hH hK).exists_mapClusterPt
      (f := l) (u := z) (le_principal_iff.mpr (Filter.mem_map.mpr (Filter.univ_mem' hzH)))
    have hwC : w ∈ (C : Set V) := mem_of_tendsto_of_mapClusterPt hf hw hzf
    obtain ⟨m, hm⟩ := hA.meet H L hH hL hHL
    have h1 : w ∈ H ∩ L := ⟨hwH, hCL hwC⟩
    have h2 : q ∈ H ∩ L := ⟨hqH, hqL⟩
    rw [hm] at h1 h2
    rw [mem_singleton_iff.mp h2, ← mem_singleton_iff.mp h1]
    exact hwC
  have hLC : L ⊆ C := by
    rw [← lf_convexHull_eq hL hK]
    exact convexHull_min hext hCcv
  have hCeq : (C : Set V) = L := hCL.antisymm hLC
  rw [hCeq]
  exact hL

/-- **Compactness of the line faces.** For a compact convex set `K` satisfying `LineAxioms K` (in
particular whenever the faces of `K` form a projective plane), the line faces form a closed, hence
compact, subset of the space of nonempty compact subsets of `V` with the Hausdorff metric. -/
theorem compactLines (hK : IsCompact K) (hcv : Convex ℝ K) (hA : LineAxioms K) :
    IsClosed (lineSet K) ∧ IsCompact (lineSet K) := by
  have hcl : IsClosed (lineSet K) := by
    refine isClosed_of_closure_subset fun C hC => ?_
    rw [mem_closure_iff_nhdsWithin_neBot] at hC
    exact isLineFace_of_tendsto hK hcv hA (l := 𝓝[lineSet K] C) (f := id)
      nhdsWithin_le_nhds self_mem_nhdsWithin
  refine ⟨hcl, (NonemptyCompacts.isCompact_subsets_of_isCompact hK).of_isClosed_subset hcl ?_⟩
  intro C hC
  exact lf_subset hC

/-- **Compactness of the extreme points.** For a compact convex set `K` satisfying `LineAxioms K`
(in particular whenever the faces of `K` form a projective plane), the set of extreme points of
`K` is closed, hence compact. -/
theorem compactExt (hK : IsCompact K) (hcv : Convex ℝ K) (hA : LineAxioms K) :
    IsClosed (K.extremePoints ℝ) ∧ IsCompact (K.extremePoints ℝ) := by
  have hLc := (compactLines hK hcv hA).2
  have hcl : IsClosed (K.extremePoints ℝ) := by
    refine isClosed_of_closure_subset fun p hp => ?_
    rw [mem_closure_iff_nhdsWithin_neBot] at hp
    set l := 𝓝[K.extremePoints ℝ] p
    have hid : Tendsto (fun x : V => x) l (𝓝 p) := nhdsWithin_le_nhds
    have hM : ∀ᶠ x in l, x ∈ K.extremePoints ℝ := self_mem_nhdsWithin
    -- a cluster line `L₀` of line faces through the points
    have hev0 : ∀ᶠ x in l, IsLineFace K (containingLine K x : Set V) ∧ x ∈ containingLine K x :=
      hM.mono fun x hx => containingLine_spec_of_exists hK (hA.exists_line_of_mem hx)
    obtain ⟨L₀, hL₀, hcl0⟩ := hLc.exists_mapClusterPt (f := l) (u := containingLine K)
      (le_principal_iff.mpr (hev0.mono fun _ h => h.1))
    have hpL₀ : p ∈ L₀ := mem_of_mapClusterPt hcl0 hid (hev0.mono fun _ h => h.2)
    -- an extreme point `s` off `L₀`, and a cluster line `L₁` of the joins to `s`
    obtain ⟨s, hs, hsL₀⟩ := lf_exists_extremePoint_not_mem hL₀ hK hcv
    have hps : p ≠ s := fun e => hsL₀ (e ▸ hpL₀)
    have hne : ∀ᶠ x in l, x ≠ s := nhdsWithin_le_nhds (eventually_ne_nhds hps)
    have hev1 : ∀ᶠ x in l, IsLineFace K (join K x s : Set V) ∧ x ∈ join K x s ∧ s ∈ join K x s :=
      (hM.and hne).mono fun x hx => join_spec hK hA hx.1 hs hx.2
    obtain ⟨L₁, hL₁, hcl1⟩ := hLc.exists_mapClusterPt (f := l) (u := fun x => join K x s)
      (le_principal_iff.mpr (hev1.mono fun _ h => h.1))
    have hpL₁ : p ∈ L₁ := mem_of_mapClusterPt hcl1 hid (hev1.mono fun _ h => h.2.1)
    have hsL₁ : s ∈ L₁ := mem_of_mapClusterPt hcl1 tendsto_const_nhds (hev1.mono fun _ h => h.2.2)
    have hne01 : (L₀ : Set V) ≠ L₁ := fun e => hsL₀ (e ▸ hsL₁)
    obtain ⟨hm, hmM⟩ := meet_spec hA hL₀ hL₁ hne01
    have : p ∈ (L₀ : Set V) ∩ L₁ := ⟨hpL₀, hpL₁⟩
    rw [hm, mem_singleton_iff] at this
    rw [this]
    exact hmM
  exact ⟨hcl, hK.of_isClosed_subset hcl extremePoints_subset⟩

end Compactness

end ProjectiveFaces.CompactLines
