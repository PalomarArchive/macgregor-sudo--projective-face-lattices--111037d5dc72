module

public import ProjectiveFaces.Cap.Ovoid
public import ProjectiveFaces.Spans.LineSpans

/-!
# The Veronesean cap of a projective plane of faces (Proposition 3.6)

Let `K` be a compact convex set in a finite-dimensional real normed space whose faces form a
projective plane, lifted to height one in `ℝ × V`. Proposition 3.6 of the paper: the projectivized
extreme rays `ℝ (1, p)`, `p ∈ ext K`, together with the projective subspaces `ℙ(E_L)` of the lifted
spans of the line faces, form a Veronesean cap in the sense of Krauss, Schillewaert and Van
Maldeghem (O. Krauss, J. Schillewaert, H. Van Maldeghem, *Veronesean representations of Moufang
planes*, Michigan Math. J. 64 (2015), §2 and Main Result):

* the extreme rays span `E_K`;
* the extreme rays in `ℙ(E_L)` are exactly those of the extreme points on `L`, and they form an
  ovoid: no three are collinear, and at each of them the lines of `ℙ(E_L)` meeting the ovoid only
  there fill the hyperplane `ℙ(T_p(L))`;
* (V1) two extreme rays lie in exactly one of the subspaces `E_L`;
* (V2) two distinct subspaces `E_L` meet in a single extreme ray (Lemma 3.1);
* (V3) for line faces through `p`, the tangent span of a third lies in the sum of those of two
  distinct ones (Proposition 3.2 at every point, by Proposition 3.5).

`veroneseanCap` states all of these. `uniqueSecantAtPole` is the consequence used in
Proposition 4.2: a projective line of `ℙ(E_L)` through an extreme ray `ℝ (1, p)` and leaving the
tangent hyperplane meets the ovoid in exactly one further point.
-/

@[expose] public section

namespace ProjectiveFaces.Cap

open Set Module
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence (IsFaceOf IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines
open ProjectiveFaces.Regular (SmoothAt IsSupportAt)
open ProjectiveFaces.Projection

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

omit [FiniteDimensional ℝ V] in
/-- The lift of a convex combination is the convex combination of the lifts. -/
theorem liftPt_combo {x y : V} {a b : ℝ} (hab : a + b = 1) :
    liftPt (a • x + b • y) = a • liftPt x + b • liftPt y := by
  ext <;> simp [liftPt, hab]

/-- The lifts of the extreme points span `E_K`. -/
theorem span_extremePoints (hK : IsCompact K) (hcv : Convex ℝ K) :
    Submodule.span ℝ (liftPt '' K.extremePoints ℝ) = spanLift K := by
  refine le_antisymm (Submodule.span_mono (image_mono extremePoints_subset)) ?_
  rw [spanLift, Submodule.span_le]
  set S := Submodule.span ℝ (liftPt '' K.extremePoints ℝ)
  have hconv : Convex ℝ {x : V | liftPt x ∈ S} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, liftPt_combo hab]
    exact S.add_mem (S.smul_mem a hx) (S.smul_mem b hy)
  have hsub : K ⊆ {x : V | liftPt x ∈ S} := by
    rw [← ProjectiveFaces.Hull.exactExt hK hcv]
    exact convexHull_min (fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩) hconv
  rintro _ ⟨x, hx, rfl⟩
  exact hsub hx

/-- A point of `K` has its lift in `E_L` exactly when it lies on the line face `L`
(`C ∩ E_L = C_L` at height one). -/
theorem liftPt_mem_spanLift_lineFace_iff {L : Set V} (hL : IsLineFace K L) {p : V}
    (hp : p ∈ K) : liftPt p ∈ spanLift L ↔ p ∈ L := by
  rw [liftPt_mem_spanLift_iff]
  constructor
  · intro hA
    have := ProjectiveFaces.Faces.faceSpanCut (lf_isExtreme hL) (lf_convex hL) (lf_nonempty hL)
    rw [this]
    exact ⟨hp, hA⟩
  · exact fun h => subset_affineSpan ℝ L h

/-- **Proposition 3.6 (Veronesean cap).** Let `K` be a compact convex set whose faces form a
projective plane. The projectivized extreme rays `ℝ (1, p)`, `p ∈ ext K`, and the subspaces
`ℙ(E_L)` of the lifted spans of the line faces form a Veronesean cap in the sense of Krauss,
Schillewaert and Van Maldeghem (Michigan Math. J. 64 (2015), §2):

1. the extreme rays span `E_K`;
2. an extreme ray lies in `E_L` exactly when its point lies on `L`;
3. no three distinct extreme rays lie on one projective line (so the rays in each `ℙ(E_L)` meet
   every projective line in at most two points);
4. at an extreme point `p` on `L` there is a supporting functional, and for any supporting
   functional `f` the tangent span `T_p(L)` is a hyperplane of `E_L`, consisting exactly of the
   `v ∈ E_L` for which the projective line `ℝ (1, p) + ℝ v` meets the ovoid only at `p`;
5. (V1) two distinct extreme rays lie in exactly one subspace of the family `{E_L}`;
6. (V2) two distinct subspaces of the family meet in a single extreme ray;
7. (V3) for line faces `L₁ ≠ L₂` and `L₃` through an extreme point `p`, with supporting
   functionals `fᵢ` at `p`, `T_p(L₃) ≤ T_p(L₁) + T_p(L₂)`. -/
theorem veroneseanCap (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K) :
    Submodule.span ℝ (liftPt '' K.extremePoints ℝ) = spanLift K ∧
    (∀ L, IsLineFace K L → ∀ p ∈ K.extremePoints ℝ, liftPt p ∈ spanLift L ↔ p ∈ L) ∧
    (∀ p q r, p ∈ K.extremePoints ℝ → q ∈ K.extremePoints ℝ → r ∈ K.extremePoints ℝ →
      p ≠ q → p ≠ r → q ≠ r → liftPt r ∉ Submodule.span ℝ {liftPt p, liftPt q}) ∧
    (∀ L, IsLineFace K L → ∀ p ∈ L ∩ K.extremePoints ℝ, (∃ f, IsSupportAt L p f) ∧
      ∀ f, IsSupportAt L p f →
        tangentSpan L p f ≤ spanLift L ∧
        finrank ℝ (tangentSpan L p f) + 1 = finrank ℝ (spanLift L) ∧
        ∀ v ∈ spanLift L, (v ∈ tangentSpan L p f ↔
          ∀ q ∈ L ∩ K.extremePoints ℝ, liftPt q ∈ Submodule.span ℝ {liftPt p, v} → q = p)) ∧
    (∀ p ∈ K.extremePoints ℝ, ∀ q ∈ K.extremePoints ℝ, p ≠ q →
      ∃! E : Submodule ℝ (ℝ × V), (∃ L, IsLineFace K L ∧ E = spanLift L) ∧
        liftPt p ∈ E ∧ liftPt q ∈ E) ∧
    (∀ L L', IsLineFace K L → IsLineFace K L' → spanLift L ≠ spanLift L' →
      ∃ x ∈ K.extremePoints ℝ, spanLift L ⊓ spanLift L' = Submodule.span ℝ {liftPt x}) ∧
    (∀ (L₁ L₂ L₃ : Set V) (p : V) (f₁ f₂ f₃ : V →ₗ[ℝ] ℝ), IsLineFace K L₁ → IsLineFace K L₂ →
      IsLineFace K L₃ → L₁ ≠ L₂ → p ∈ K.extremePoints ℝ → p ∈ L₁ → p ∈ L₂ → p ∈ L₃ →
      IsSupportAt L₁ p f₁ → IsSupportAt L₂ p f₂ → IsSupportAt L₃ p f₃ →
      tangentSpan L₃ p f₃ ≤ tangentSpan L₁ p f₁ ⊔ tangentSpan L₂ p f₂) := by
  refine ⟨span_extremePoints hK hcv, fun L hL p hp => liftPt_mem_spanLift_lineFace_iff hL hp.1,
    fun p q r hp hq hr => liftPt_not_mem_span_pair hp hq hr, ?_, ?_, ?_, ?_⟩
  · intro L hL p hp
    refine ⟨ProjectiveFaces.Regular.exists_support_of_mem hK hcv hP hL hp, fun f hf =>
      ⟨inf_le_left, finrank_tangentSpan hf, fun v hv =>
        mem_tangentSpan_iff_secant hK hcv hP hL hp hf hv⟩⟩
  · intro p hp q hq hpq
    obtain ⟨L, ⟨hL, hpL, hqL⟩, huniq⟩ := hP.2.1 p hp q hq hpq
    refine ⟨spanLift L, ⟨⟨L, hL, rfl⟩, Submodule.subset_span ⟨p, hpL, rfl⟩,
      Submodule.subset_span ⟨q, hqL, rfl⟩⟩, ?_⟩
    rintro E ⟨⟨L', hL', rfl⟩, hpE, hqE⟩
    rw [liftPt_mem_spanLift_lineFace_iff hL' hp.1] at hpE
    rw [liftPt_mem_spanLift_lineFace_iff hL' hq.1] at hqE
    rw [huniq L' ⟨hL', hpE, hqE⟩]
  · intro L L' hL hL' hne
    have hne' : L ≠ L' := fun h => hne (h ▸ rfl)
    obtain ⟨hmeet, hmM⟩ := meet_spec hP.lineAxioms hL hL' hne'
    have hm : meet L L' ∈ L ∩ L' := hmeet ▸ mem_singleton _
    exact ⟨meet L L', hmM,
      (ProjectiveFaces.Spans.lineSpanMeet hK hcv hP hL hL' hne' hm.1 hm.2).1⟩
  · intro L₁ L₂ L₃ p f₁ f₂ f₃ hL₁ hL₂ hL₃ hne hp hp₁ hp₂ hp₃ hf₁ hf₂ hf₃
    obtain ⟨h, hh⟩ := exists_exposingFamily hcv
    rw [← (ProjectiveFaces.AllCentres.allCentreProjection hK hcv hP hh hp).1 L₁ L₂ f₁ f₂ hL₁ hL₂
      hne hp₁ hp₂ hf₁ hf₂]
    exact ProjectiveFaces.AllCentres.tangentSpan_le_centreSpace hK hcv hP hh hL₃ ⟨hp₃, hp⟩ hf₃

/-- **A unique secant through a pole** (used in Proposition 4.2(i)). Let `p` be an extreme point
of `K` on the line face `L`, `T` the tangent span `T_p(L)` (in the sense of `IsTangentSpan`), and
`v ∈ E_L` outside `T`. Then the projective line `ℝ (1, p) + ℝ v` contains the lift of exactly one
extreme point of `K` on `L` other than `p`. -/
theorem uniqueSecantAtPole (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
    {L : Set V} (hL : IsLineFace K L) {p : V} (hp : p ∈ L ∩ K.extremePoints ℝ)
    {T : Submodule ℝ (ℝ × V)} (hT : IsTangentSpan L p T) {v : ℝ × V} (hv : v ∈ spanLift L)
    (hvT : v ∉ T) :
    ∃! q, q ∈ L ∩ K.extremePoints ℝ ∧ q ≠ p ∧ liftPt q ∈ Submodule.span ℝ {liftPt p, v} := by
  obtain ⟨f, hf⟩ := ProjectiveFaces.Regular.exists_support_of_mem hK hcv hP hL hp
  have hs := ProjectiveFaces.AllCentres.smoothOnAllLines hK hcv hP hL hp
  rw [(isTangentSpan_iff hs hf).1 hT, mem_tangentSpan_iff_secant hK hcv hP hL hp hf hv] at hvT
  push Not at hvT
  obtain ⟨q, hq, hqv, hqp⟩ := hvT
  refine ⟨q, ⟨hq, hqp, hqv⟩, ?_⟩
  rintro q' ⟨hq', hq'p, hq'v⟩
  by_contra hne
  rw [liftPt_mem_span_pair_iff] at hqv hq'v
  obtain ⟨b, rfl⟩ := hqv
  obtain ⟨b', rfl⟩ := hq'v
  set u := v.2 - v.1 • p
  have hb : b ≠ 0 := fun h => hqp (by simp [h])
  refine liftPt_not_mem_span_pair hp.2 hq.2 hq'.2 (Ne.symm hqp) (Ne.symm hq'p) (Ne.symm hne) ?_
  rw [liftPt_mem_span_pair_iff]
  refine ⟨b' / b, ?_⟩
  simp only [liftPt, one_smul]
  rw [show p + b • u - p = b • u by abel, smul_smul, div_mul_cancel₀ _ hb]

end ProjectiveFaces.Cap
