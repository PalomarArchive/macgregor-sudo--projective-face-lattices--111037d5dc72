module

public import ProjectiveFaces.SupportIncidence.Basic

/-!
# From the two conditions on supports to the two incidence conditions

Let `K ⊆ ℝ^N` be compact and convex with full affine hull, `M = ext K` and `c` an interior point.
Condition (i): any two distinct points of `M` are zeros of one member of the family
`E = supportFamily K c`. Condition (ii): two distinct members of `E` have exactly one common zero
in `M`.

* `midpoints_of_shared`: (i) puts the midpoint of two distinct points of `M` on the relative
  boundary (condition (a) of the pyramid proposition).
* `exists_support_of_lineFace`: a maximal proper face `L` is the zero set in `K` of a normalized
  supporting functional (the face is exposed).
* `two_of_lineFace`: under (i) a maximal proper face contains two distinct points of `M`, so its
  normalized exposing functional lies in `E`.
* `maxFaces_meet`: (i) and (ii) make distinct maximal proper faces meet in a single point
  (condition (b)).

This is the first paragraph of the proof of the paper's proposition on pairwise intersections of
zero sets.
-/

@[expose] public section

namespace ProjectiveFaces.SupportIncidence

open Set Module ProjectiveFacesTargets ProjectiveFaces.SupportBase ProjectiveFaces.SupportData
open ProjectiveFaces.Pyramid ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence (IsFaceOf IsLineFace)

variable {N : ℕ}

/-- Condition (i): any two distinct extreme points are zeros of one member of `E`. -/
def SharedZeros (K : Set (U N)) (c : U N) : Prop :=
  ∀ p ∈ K.extremePoints ℝ, ∀ q ∈ K.extremePoints ℝ, p ≠ q →
    ∃ e ∈ supportFamily K c, affEval e p = 0 ∧ affEval e q = 0

/-- Condition (ii): two distinct members of `E` have exactly one common extreme zero. -/
def OneCommonZero (K : Set (U N)) (c : U N) : Prop :=
  ∀ e ∈ supportFamily K c, ∀ f ∈ supportFamily K c, e ≠ f →
    ∃! x, x ∈ zeros K e ∧ x ∈ zeros K f

/-- Condition (i) places the midpoint of two distinct extreme points on the relative boundary. -/
theorem midpoints_of_shared {K : Set (U N)} (hcv : Convex ℝ K) {c : U N} (hcK : c ∈ K)
    (hi : SharedZeros K c) : MidpointsInFrontier K := by
  intro p hp q hq hpq
  obtain ⟨e, he, hp0, hq0⟩ := hi p hp q hq hpq
  have hm0 : affEval e (midpoint ℝ p q) = 0 := by
    rw [affEval_midpoint, hp0, hq0, midpoint_self]
  have hmK : midpoint ℝ p q ∈ K := hcv.segment_subset hp.1 hq.1 (midpoint_mem_segment p q)
  refine mem_intrinsicFrontier hmK fun hmi => ?_
  have := eq_zero_of_intrinsicInterior he.1 hmi hm0 c hcK
  rw [he.2.1] at this
  exact one_ne_zero this

/-- The coefficients of `x ↦ h (1, x)` for a linear functional `h` on `ℝ × ℝ^N`. -/
noncomputable def coefOf (h : ℝ × U N →ₗ[ℝ] ℝ) : ℝ × U N :=
  coefLin (h (1, 0)) (h ∘ₗ LinearMap.inr ℝ ℝ (U N))

theorem affEval_coefOf (h : ℝ × U N →ₗ[ℝ] ℝ) (x : U N) : affEval (coefOf h) x = h (liftPt x) := by
  rw [coefOf, affEval_coefLin, LinearMap.comp_apply, LinearMap.inr_apply, ← map_add]
  simp [liftPt]

/-- A maximal proper face is the zero set in `K` of a normalized supporting functional. -/
theorem exists_support_of_lineFace {K : Set (U N)} (hcv : Convex ℝ K)
    (hfull : affineSpan ℝ K = ⊤) {c : U N} (hc : c ∈ interior K) {L : Set (U N)}
    (hL : IsLineFace K L) :
    ∃ e, IsSupport K c e ∧ ∀ x ∈ K, (affEval e x = 0 ↔ x ∈ L) := by
  obtain ⟨⟨hLc, hLe⟩, hLne, hLK, hmax⟩ := hL
  obtain ⟨h, -, hnn, hiff⟩ :=
    Faces.exposeCoatom hcv hLc hLe hLne hLK fun H hHc hH hLH => hmax H ⟨hHc, hH⟩ hLH
  have hnn' : ∀ x ∈ K, 0 ≤ affEval (coefOf h) x := fun x hx => by
    rw [affEval_coefOf]; exact hnn _ (liftPt_mem_liftCone hx)
  have hz : ∀ x ∈ K, (affEval (coefOf h) x = 0 ↔ x ∈ L) := by
    intro x hx
    rw [affEval_coefOf]
    have h1 := hiff (liftPt x)
    have h2 : liftPt x ∈ liftCone L ↔ x ∈ L := by
      have := Set.ext_iff.mp (slice hLc) x
      exact this
    constructor
    · intro h0; exact h2.1 (h1.1 ⟨liftPt_mem_liftCone hx, h0⟩)
    · intro hxL; exact (h1.2 (h2.2 hxL)).2
  have hne : coefOf h ≠ 0 := by
    intro h0
    apply hLK
    refine Subset.antisymm hLe.1 fun x hx => (hz x hx).1 ?_
    rw [h0, affEval_zero]
  obtain ⟨x₀, hx₀⟩ := hLne
  obtain ⟨-, hS, hsame⟩ := renormalize hfull hne hnn' ⟨x₀, hLe.1 hx₀, (hz x₀ (hLe.1 hx₀)).2 hx₀⟩ hc
  exact ⟨_, hS, fun x hx => (hsame x).trans (hz x hx)⟩

/-- Under (i), every maximal proper face contains two distinct extreme points of `K`. -/
theorem two_of_lineFace {K : Set (U N)} (hKc : IsCompact K) (hcv : Convex ℝ K)
    (hdim : 1 ≤ finrank ℝ (vectorSpan ℝ K)) {c : U N} (hcK : c ∈ K) (hi : SharedZeros K c)
    {L : Set (U N)} (hL : IsLineFace K L) :
    ∃ p ∈ K.extremePoints ℝ, ∃ q ∈ K.extremePoints ℝ, p ≠ q ∧ p ∈ L ∧ q ∈ L := by
  have hLcpt : IsCompact L := CompactLines.lf_isCompact hL hKc
  obtain ⟨⟨hLc, hLe⟩, hLne, hLK, hmax⟩ := hL
  obtain ⟨p, hp⟩ := hLcpt.extremePoints_nonempty hLne
  have hpK : p ∈ K.extremePoints ℝ := hLe.extremePoints_subset_extremePoints hp
  by_contra hcon
  push Not at hcon
  -- `L = {p}`
  have hLp : L ⊆ {p} := by
    rw [← Hull.exactExt hLcpt hLc]
    refine convexHull_min (fun y hy => ?_) (convex_singleton p)
    by_contra hyp
    exact hcon p hpK y (hLe.extremePoints_subset_extremePoints hy) (Ne.symm hyp)
      (extremePoints_subset hp) (extremePoints_subset hy)
  obtain ⟨a, ha, b, hb, hab⟩ := exists_two_extremePoints hKc hcv hdim
  obtain ⟨q, hq, hqp⟩ : ∃ q ∈ K.extremePoints ℝ, q ≠ p := by
    by_cases h : a = p
    · exact ⟨b, hb, fun e => hab (h.trans e.symm)⟩
    · exact ⟨a, ha, h⟩
  obtain ⟨e, he, hp0, hq0⟩ := hi p hpK q hq (Ne.symm hqp)
  obtain ⟨hGc, hG⟩ := zeroSet_face hcv he.1
  rcases hmax _ ⟨hGc, hG⟩ (fun y hy => by
      rw [hLp hy]; exact ⟨hpK.1, hp0⟩) with h | h
  · have : q ∈ L := by rw [← h]; exact ⟨hq.1, hq0⟩
    exact hqp (hLp this)
  · have : c ∈ {x ∈ K | affEval e x = 0} := by rw [h]; exact hcK
    have h1 : affEval e c = 0 := this.2
    rw [he.2.1] at h1
    exact one_ne_zero h1

/-- Conditions (i) and (ii) make two distinct maximal proper faces meet in exactly one point. -/
theorem maxFaces_meet {K : Set (U N)} (hKc : IsCompact K) (hcv : Convex ℝ K)
    (hfull : affineSpan ℝ K = ⊤) (hN : 0 < N) {c : U N} (hc : c ∈ interior K)
    (hi : SharedZeros K c) (hii : OneCommonZero K c) : MaxFacesMeetInPoint K := by
  have hcK : c ∈ K := interior_subset hc
  have hdim := one_le_finrank_of_full hfull hN
  have hfam : ∀ L, IsLineFace K L → ∃ e ∈ supportFamily K c, ∀ x ∈ K, (affEval e x = 0 ↔ x ∈ L) := by
    intro L hL
    obtain ⟨e, he, hz⟩ := exists_support_of_lineFace hcv hfull hc hL
    obtain ⟨p, hp, q, hq, hpq, hpL, hqL⟩ := two_of_lineFace hKc hcv hdim hcK hi hL
    exact ⟨e, mem_family he hp hq hpq ((hz p hp.1).2 hpL) ((hz q hq.1).2 hqL), hz⟩
  intro L L' hL hL' hLL'
  obtain ⟨e, he, hz⟩ := hfam L hL
  obtain ⟨f, hf, hz'⟩ := hfam L' hL'
  have hLsub : L ⊆ K := hL.1.2.1
  have hL'sub : L' ⊆ K := hL'.1.2.1
  have hef : e ≠ f := by
    rintro rfl
    apply hLL'
    ext x
    constructor
    · intro hx; exact (hz' x (hLsub hx)).1 ((hz x (hLsub hx)).2 hx)
    · intro hx; exact (hz x (hL'sub hx)).1 ((hz' x (hL'sub hx)).2 hx)
  obtain ⟨x, ⟨hxe, hxf⟩, huniq⟩ := hii e he f hf hef
  have hxL : x ∈ L := (hz x hxe.1.1).1 hxe.2
  have hxL' : x ∈ L' := (hz' x hxf.1.1).1 hxf.2
  refine ⟨x, Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hxL, hxL'⟩)⟩
  have hSe : IsExtreme ℝ K (L ∩ L') := hL.1.2.inter hL'.1.2
  have hSc : Convex ℝ (L ∩ L') := hL.1.1.inter hL'.1.1
  have hScpt : IsCompact (L ∩ L') := CompactLines.isCompact_of_face hKc hSc hSe
  rw [← Hull.exactExt hScpt hSc]
  refine convexHull_min (fun y hy => ?_) (convex_singleton x)
  have hyK : y ∈ K.extremePoints ℝ := hSe.extremePoints_subset_extremePoints hy
  have hyS : y ∈ L ∩ L' := extremePoints_subset hy
  exact huniq y ⟨⟨hyK, (hz y hyK.1).2 hyS.1⟩, ⟨hyK, (hz' y hyK.1).2 hyS.2⟩⟩

end ProjectiveFaces.SupportIncidence
