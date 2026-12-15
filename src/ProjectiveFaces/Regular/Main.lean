module

public import ProjectiveFaces.Regular.Normals
public import ProjectiveFaces.PlaneTopology
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Regular centres are dense (Lemma 3.4)

Let `K` be a compact convex set in a finite-dimensional real normed space whose faces form a
projective plane.

* `contactDense_of_convex`: for a compact convex set `L`, every point of its relative boundary is
  a limit of smooth points of `L`; the smooth points are contact points of largest balls inscribed
  in `L` (in its affine hull, for a Euclidean norm) centred at relative interior points.
* `contactDense`: on a line face `L` of `K`, every extreme point of `K` on `L` is a limit of smooth
  points of `L`, and every smooth point of `L` is an extreme point of `K`.
* `regularDense` (Lemma 3.4): regular centres are dense in the set of extreme points.
* `regularDense_off`: regular centres lying off any finite family of line faces are dense in the
  set of extreme points.

The proof of density follows Labardini-Fragoso, Neumann-Coto and Takane (D. Labardini-Fragoso,
M. Neumann-Coto, M. Takane, *Cones and convex bodies with modular face lattices*, Proc. Amer. Math.
Soc. 140 (2012), 4337–4350): for fixed extreme points `a ≠ b`, the extreme points `p` off the line
face `ab` at which the line face `ap` is smooth form a dense `G_δ` (a limit of unit normals is a
unit normal, so the sets where all unit normals are `1/(k+1)`-close are open), and Baire's theorem
applies on the compact set of extreme points. Every line face has empty interior in the set of
extreme points, since a second line face through any of its points meets it only there and its
extreme points form a connected sphere of positive dimension.
-/

@[expose] public section

namespace ProjectiveFaces.Regular

open Set Metric Filter Module TopologicalSpace
open scoped RealInnerProductSpace _root_.Topology
open ProjectiveFaces.Incidence (IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Points of the relative boundary of a compact convex set are limits of its smooth points. -/
theorem contactDense_of_convex {L : Set V} (hLc : IsCompact L) (hL : Convex ℝ L) :
    intrinsicFrontier ℝ L ⊆ closure {x | SmoothAt L x} := by
  intro p hp
  have hpL : p ∈ L := intrinsicFrontier_subset hLc.isClosed hp
  rw [← intrinsicClosure_sdiff_intrinsicInterior] at hp
  exact mem_closure_smoothAt_of_not_mem hLc hL hpL hp.2

section Plane

variable {K : Set V} (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
include hK hcv hP

/-- A smooth point of a line face is an extreme point of `K` on it. -/
theorem smoothAt_subset {L : Set V} (hL : IsLineFace K L) {x : V} (hx : SmoothAt L x) :
    x ∈ L ∩ K.extremePoints ℝ := by
  obtain ⟨hxL, ⟨f, hf⟩, -⟩ := hx
  rw [← (ProjectiveFaces.PlaneTopology.lineFace_frontier hK hcv hP hL).1,
    ← intrinsicClosure_sdiff_intrinsicInterior]
  exact ⟨subset_intrinsicClosure hxL, not_mem_intrinsicInterior_of_support hf⟩

/-- An extreme point of `K` on a line face has a supporting functional of that face. -/
theorem exists_support_of_mem {L : Set V} (hL : IsLineFace K L) {p : V}
    (hp : p ∈ L ∩ K.extremePoints ℝ) : ∃ f, IsSupportAt L p f := by
  have hfr : p ∈ intrinsicFrontier ℝ L := by
    rw [(ProjectiveFaces.PlaneTopology.lineFace_frontier hK hcv hP hL).1]
    exact hp
  have hpL : p ∈ L := intrinsicFrontier_subset (lf_isCompact hL hK).isClosed hfr
  rw [← intrinsicClosure_sdiff_intrinsicInterior] at hfr
  exact ProjectiveFaces.Faces.exists_support_of_not_mem_intrinsicInterior (lf_convex hL) hpL hfr.2

/-- **Smooth points on a line face.** Every extreme point of `K` on a line face `L` is a limit of
smooth points of `L`, and the smooth points of `L` are extreme points of `K`. -/
theorem contactDense {L : Set V} (hL : IsLineFace K L) :
    L ∩ K.extremePoints ℝ ⊆ closure {x | SmoothAt L x} ∧
      {x | SmoothAt L x} ⊆ L ∩ K.extremePoints ℝ := by
  refine ⟨fun p hp => ?_, fun x hx => smoothAt_subset hK hcv hP hL hx⟩
  rw [← (ProjectiveFaces.PlaneTopology.lineFace_frontier hK hcv hP hL).1] at hp
  exact contactDense_of_convex (lf_isCompact hL hK) (lf_convex hL) hp

/-- The extreme points of `K` on a line face form a preconnected set. -/
theorem isPreconnected_lineFace {L : Set V} (hL : IsLineFace K L) :
    IsPreconnected (L ∩ K.extremePoints ℝ) := by
  rw [← (ProjectiveFaces.PlaneTopology.lineFace_frontier hK hcv hP hL).1]
  obtain ⟨e⟩ := ProjectiveFaces.PlaneTopology.lineSphere hK hL
  have h2 := ProjectiveFaces.PlaneTopology.two_le_finrank_lineFace hK hcv hP hL
  set n := finrank ℝ (vectorSpan ℝ L)
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    exact_mod_cast h2
  have hconn := isConnected_sphere hrank (0 : EuclideanSpace ℝ (Fin n)) zero_le_one
  have := isConnected_iff_connectedSpace.mp hconn
  have : ConnectedSpace (intrinsicFrontier ℝ L) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  exact (isConnected_iff_connectedSpace.mpr this).isPreconnected

/-- A line face has empty interior in the set of extreme points: every extreme point is a limit of
extreme points off a given line face. -/
theorem extremePoints_subset_closure_diff {L : Set V} (hL : IsLineFace K L) :
    K.extremePoints ℝ ⊆ closure (K.extremePoints ℝ \ L) := by
  intro m hm
  by_cases hmL : m ∉ L
  · exact subset_closure ⟨hm, hmL⟩
  push Not at hmL
  obtain ⟨L', hL', hmL', hne⟩ := LineAxioms.exists_other_line hP.lineAxioms hK hcv hL hmL hm
  -- a second point of `L'`
  obtain ⟨q, hq, hqm⟩ : ∃ q ∈ L' ∩ K.extremePoints ℝ, q ≠ m := by
    obtain ⟨p₁, hp₁, p₂, hp₂, h12⟩ := LineAxioms.exists_two_of_isLineFace hP.lineAxioms hK hcv hL'
    by_cases h : p₁ = m
    · exact ⟨p₂, hp₂, fun h' => h12 (h.trans h'.symm)⟩
    · exact ⟨p₁, hp₁, h⟩
  have hinter : L ∩ L' = {m} := by
    obtain ⟨h1, -⟩ := ProjectiveFaces.PlaneTopology.lineFace_inter hP hL hL' hne.symm
    have : m ∈ L ∩ L' := ⟨hmL, hmL'⟩
    rw [h1] at this ⊢
    rw [this]
  -- `m` is not isolated in `L' ∩ ext K`
  have hcl : m ∈ closure ((L' ∩ K.extremePoints ℝ) \ {m}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_contra hcon
    push Not at hcon
    have hsub : L' ∩ K.extremePoints ℝ ⊆ ball m (ε / 2) ∪ (closedBall m (ε / 2))ᶜ := by
      intro x hx
      by_cases hxm : x = m
      · left
        rw [hxm]
        exact mem_ball_self (by linarith)
      · right
        have := hcon x ⟨hx, hxm⟩
        rw [mem_compl_iff, mem_closedBall, dist_comm]
        linarith
    have hdisj : Disjoint (ball m (ε / 2)) (closedBall m (ε / 2))ᶜ :=
      disjoint_compl_right_iff_subset.mpr ball_subset_closedBall
    have hall := (isPreconnected_lineFace hK hcv hP hL').subset_left_of_subset_union
      isOpen_ball isClosed_closedBall.isOpen_compl hdisj hsub
      ⟨m, ⟨hmL', hm⟩, mem_ball_self (by linarith)⟩
    have h1 := hall hq
    have h2 := hcon q ⟨hq, hqm⟩
    rw [mem_ball, dist_comm] at h1
    linarith
  refine closure_mono ?_ hcl
  rintro x ⟨⟨hxL', hx⟩, hxm⟩
  refine ⟨hx, fun hxL => hxm ?_⟩
  have : x ∈ L ∩ L' := ⟨hxL, hxL'⟩
  rwa [hinter] at this

end Plane

/-! ### The Baire argument -/

section Baire

variable {K : Set V}

/-- The Euclidean structure used to measure normals. -/
noncomputable abbrev eucl (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : V ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V)) :=
  toEuclidean

/-- Extreme points `p ≠ a` such that any two unit normals of the line face `ap` at `p` are within
`1/(k+1)`. -/
def good (K : Set V) (a : V) (k : ℕ) : Set V :=
  {p | p ≠ a ∧ ∀ u ∈ normals (eucl V) (join K a p : Set V) p,
    ∀ v ∈ normals (eucl V) (join K a p : Set V) p, dist u v < 1 / ((k : ℝ) + 1)}

variable (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
include hK hcv hP

/-- The sets `good K a k` are relatively open in the set of extreme points. -/
theorem good_open {a : V} (ha : a ∈ K.extremePoints ℝ) (k : ℕ) {p : V}
    (hp : p ∈ K.extremePoints ℝ) (hpg : p ∈ good K a k) :
    ∃ δ > 0, ∀ q ∈ K.extremePoints ℝ, dist q p < δ → q ∈ good K a k := by
  have hA := hP.lineAxioms
  by_contra hcon
  push Not at hcon
  have hpa : 0 < dist p a := dist_pos.mpr hpg.1
  have hex : ∀ j : ℕ, ∃ q ∈ K.extremePoints ℝ,
      dist q p < min (1 / ((j : ℝ) + 1)) (dist p a) ∧ q ∉ good K a k :=
    fun j => hcon _ (lt_min (by positivity) hpa)
  choose q hqM hqd hqbad using hex
  have hqa : ∀ j, q j ≠ a := by
    intro j h
    have := lt_of_lt_of_le (hqd j) (min_le_right _ _)
    rw [h, dist_comm] at this
    exact lt_irrefl _ this
  have hbad : ∀ j, ∃ u ∈ normals (eucl V) (join K a (q j) : Set V) (q j),
      ∃ v ∈ normals (eucl V) (join K a (q j) : Set V) (q j), 1 / ((k : ℝ) + 1) ≤ dist u v := by
    intro j
    have := hqbad j
    simp only [good, mem_ofPred_eq, not_and, not_forall, not_lt] at this
    obtain ⟨u, hu, v, hv, h⟩ := this (hqa j)
    exact ⟨u, hu, v, hv, h⟩
  choose u hu v hv huv using hbad
  have hq : Tendsto q atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun j => dist_nonneg) (fun j => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact (lt_of_lt_of_le (hqd j) (min_le_left _ _)).le
  -- pass to a subsequence along which the normals converge
  set S := sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ V))) 1
  have hS : IsCompact (S ×ˢ S) := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have hmemS : ∀ j, (u j, v j) ∈ S ×ˢ S := fun j =>
    ⟨mem_sphere_zero_iff_norm.mpr (hu j).1, mem_sphere_zero_iff_norm.mpr (hv j).1⟩
  obtain ⟨⟨u₀, v₀⟩, -, φ, hφ, hlim⟩ := hS.tendsto_subseq hmemS
  -- the line faces converge
  have hjoin : Tendsto (fun j => join K a (q (φ j))) atTop (𝓝 (join K a p)) := by
    have hcont := (joinContinuous hK hcv hA).continuousWithinAt
      (x := (a, p)) ⟨ha, hp, fun h => hpg.1 h.symm⟩
    have h1 : Tendsto (fun j => (a, q (φ j))) atTop
        (𝓝[{x : V × V | x.1 ∈ K.extremePoints ℝ ∧ x.2 ∈ K.extremePoints ℝ ∧ x.1 ≠ x.2}] (a, p)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds (hq.comp hφ.tendsto_atTop),
        Eventually.of_forall fun j => ⟨ha, hqM _, fun h => hqa _ h.symm⟩⟩
    exact hcont.tendsto.comp h1
  obtain ⟨d, -, hd⟩ := ProjectiveFaces.PlaneTopology.commonLineDim hK hcv hP
  have hLp := (join_spec hK hA ha hp (fun h => hpg.1 h.symm)).1
  have hdim : ∀ j, finrank ℝ (vectorSpan ℝ (join K a (q (φ j)) : Set V)) ≤
      finrank ℝ (vectorSpan ℝ (join K a p : Set V)) := by
    intro j
    rw [hd _ hLp, hd _ (join_spec hK hA ha (hqM _) (fun h => hqa _ h.symm)).1]
  have happrox := approx_of_tendsto hjoin
  have hu₀ := mem_normals_of_tendsto (eucl V) happrox hdim (hq.comp hφ.tendsto_atTop)
    (fun j => hu (φ j)) hlim.fst_nhds
  have hv₀ := mem_normals_of_tendsto (eucl V) happrox hdim (hq.comp hφ.tendsto_atTop)
    (fun j => hv (φ j)) hlim.snd_nhds
  have hdist : 1 / ((k : ℝ) + 1) ≤ dist u₀ v₀ :=
    ge_of_tendsto' (hlim.fst_nhds.dist hlim.snd_nhds) fun j => huv (φ j)
  have := hpg.2 u₀ hu₀ v₀ hv₀
  linarith

omit hK hcv hP in
/-- A smooth point of `ap` lies in every `good K a k`. -/
theorem mem_good_of_smoothAt {a p : V} (hpa : p ≠ a) (hs : SmoothAt (join K a p : Set V) p)
    (k : ℕ) : p ∈ good K a k := by
  refine ⟨hpa, fun u hu v hv => ?_⟩
  rw [eq_of_mem_normals (eucl V) hs hu hv, dist_self]
  positivity

/-- A point of every `good K a k` is smooth on `ap`. -/
theorem smoothAt_of_mem_good {a p : V} (ha : a ∈ K.extremePoints ℝ)
    (hp : p ∈ K.extremePoints ℝ) (hg : ∀ k, p ∈ good K a k) :
    SmoothAt (join K a p : Set V) p := by
  have hpa : p ≠ a := (hg 0).1
  obtain ⟨hL, -, hpL⟩ := join_spec hK hP.lineAxioms ha hp (fun h => hpa h.symm)
  refine smoothAt_of_normals (eucl V) hpL (exists_support_of_mem hK hcv hP hL ⟨hpL, hp⟩)
    fun u hu v hv => ?_
  by_contra hne
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
  have := (hg k).2 u hu v hv
  linarith

/-- Extreme points off the line face `L₀ ∋ a` at which `ap` is smooth are dense. -/
theorem dense_smooth_join {a : V} (ha : a ∈ K.extremePoints ℝ) {L₀ : Set V}
    (hL₀ : IsLineFace K L₀) (haL₀ : a ∈ L₀) :
    K.extremePoints ℝ ⊆ closure {p | p ∈ K.extremePoints ℝ ∧ p ∉ L₀ ∧
      SmoothAt (join K a p : Set V) p} := by
  have hA := hP.lineAxioms
  refine (extremePoints_subset_closure_diff hK hcv hP hL₀).trans ?_
  refine closure_minimal (fun p ⟨hp, hpL₀⟩ => ?_) isClosed_closure
  have hpa : p ≠ a := fun h => hpL₀ (h ▸ haL₀)
  obtain ⟨hL, haL, hpL⟩ := join_spec hK hA ha hp (fun h => hpa h.symm)
  have hcl := (contactDense hK hcv hP hL).1 ⟨hpL, hp⟩
  have hopen : IsOpen L₀ᶜ := (lf_isCompact hL₀ hK).isClosed.isOpen_compl
  refine closure_mono ?_ (hopen.inter_closure ⟨hpL₀, hcl⟩)
  rintro x ⟨hxL₀, hx⟩
  obtain ⟨hxL, hxM⟩ := smoothAt_subset hK hcv hP hL hx
  have hxa : x ≠ a := fun h => hxL₀ (h ▸ haL₀)
  have hjoin := eq_join hK hA ha hxM (fun h => hxa h.symm) hL haL hxL
  refine ⟨hxM, hxL₀, ?_⟩
  rw [← hjoin]
  exact hx

/-- **Regular centres off finitely many line faces are dense** in the set of extreme points. -/
theorem regularDense_off {n : ℕ} (Ls : Fin n → Set V) (hLs : ∀ i, IsLineFace K (Ls i)) :
    K.extremePoints ℝ ⊆ closure {p | IsRegularCentre K p ∧ ∀ i, p ∉ Ls i} := by
  have hA := hP.lineAxioms
  -- two distinct extreme points on a line face
  obtain ⟨L₀, -, hL₀, -, -⟩ := hP.2.2.2.2
  obtain ⟨a, ⟨haL₀, ha⟩, b, ⟨hbL₀, hb⟩, hab⟩ := LineAxioms.exists_two_of_isLineFace hA hK hcv hL₀
  set M := K.extremePoints ℝ
  have hMc : IsCompact M := (compactExt hK hcv hA).2
  have : CompactSpace M := isCompact_iff_compactSpace.mp hMc
  have hL₀c : IsClosed L₀ := (lf_isCompact hL₀ hK).isClosed
  -- open dense sets in the compact space `M`
  let A : V → ℕ → Set M := fun c k => {x | (x : V) ∉ L₀ ∧ (x : V) ∈ good K c k}
  have hAopen : ∀ c ∈ M, ∀ k, IsOpen (A c k) := by
    intro c hc k
    rw [Metric.isOpen_iff]
    rintro x ⟨hxL₀, hxg⟩
    obtain ⟨δ₁, hδ₁, h₁⟩ := good_open hK hcv hP hc k x.2 hxg
    obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.isOpen_iff.mp hL₀c.isOpen_compl x hxL₀
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy => ?_⟩
    rw [mem_ball, Subtype.dist_eq] at hy
    exact ⟨h₂ (mem_ball.mpr (lt_of_lt_of_le hy (min_le_right _ _))),
      h₁ _ y.2 (lt_of_lt_of_le hy (min_le_left _ _))⟩
  have hAdense : ∀ c ∈ M, c ∈ L₀ → ∀ k, Dense (A c k) := by
    intro c hc hcL₀ k
    rw [Subtype.dense_iff]
    refine (dense_smooth_join hK hcv hP hc hL₀ hcL₀).trans (closure_mono ?_)
    rintro p ⟨hp, hpL₀, hs⟩
    exact ⟨⟨p, hp⟩, ⟨hpL₀, mem_good_of_smoothAt (fun h => hpL₀ (by rw [h]; exact hcL₀)) hs k⟩, rfl⟩
  let C : Set M := ⋂ i, Subtype.val ⁻¹' (Ls i)ᶜ
  have hCopen : IsOpen C := isOpen_iInter_of_finite fun i =>
    ((lf_isCompact (hLs i) hK).isClosed.isOpen_compl).preimage continuous_subtype_val
  have hCdense : Dense C := by
    refine dense_iInter_of_isOpen (fun i =>
      ((lf_isCompact (hLs i) hK).isClosed.isOpen_compl).preimage continuous_subtype_val)
      fun i => ?_
    rw [Subtype.dense_iff]
    refine (extremePoints_subset_closure_diff hK hcv hP (hLs i)).trans (closure_mono ?_)
    rintro p ⟨hp, hpL⟩
    exact ⟨⟨p, hp⟩, hpL, rfl⟩
  let g : ℕ → Set M := fun k => A a k ∩ A b k ∩ C
  have hgopen : ∀ k, IsOpen (g k) := fun k =>
    ((hAopen a ha k).inter (hAopen b hb k)).inter hCopen
  have hgdense : ∀ k, Dense (g k) := fun k =>
    ((hAdense a ha haL₀ k).inter_of_isOpen_left (hAdense b hb hbL₀ k)
      (hAopen a ha k)).inter_of_isOpen_left hCdense ((hAopen a ha k).inter (hAopen b hb k))
  have hD := dense_iInter_of_isOpen_nat hgopen hgdense
  rw [Subtype.dense_iff] at hD
  refine hD.trans (closure_mono ?_)
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_iInter] at hx
  have hxL₀ : (x : V) ∉ L₀ := (hx 0).1.1.1
  have hsa := smoothAt_of_mem_good hK hcv hP ha x.2 fun k => (hx k).1.1.2
  have hsb := smoothAt_of_mem_good hK hcv hP hb x.2 fun k => (hx k).1.2.2
  have hxa : (x : V) ≠ a := (hx 0).1.1.2.1
  have hxb : (x : V) ≠ b := (hx 0).1.2.2.1
  obtain ⟨hLa, haLa, hxLa⟩ := join_spec hK hA ha x.2 (fun h => hxa h.symm)
  obtain ⟨hLb, hbLb, hxLb⟩ := join_spec hK hA hb x.2 (fun h => hxb h.symm)
  refine ⟨⟨x.2, _, _, hLa, hLb, fun heq => hxL₀ ?_, hsa, hsb⟩, fun i => ?_⟩
  · -- `a, b ∈ join K a x`, so it is `L₀`
    have hbLa : b ∈ (join K a x : Set V) := heq ▸ hbLb
    have := LineAxioms.eq_of_mem hA hLa hL₀ hab haLa haL₀ hbLa hbL₀
    rw [← this]
    exact hxLa
  · have := (hx 0).2
    rw [mem_iInter] at this
    exact this i

/-- **Lemma 3.4.** Regular centres are dense in the set of extreme points. -/
theorem regularDense : K.extremePoints ℝ ⊆ closure {p | IsRegularCentre K p} :=
  (regularDense_off hK hcv hP (n := 0) Fin.elim0 fun i => i.elim0).trans
    (closure_mono fun _ hp => hp.1)

end Baire

end ProjectiveFaces.Regular
