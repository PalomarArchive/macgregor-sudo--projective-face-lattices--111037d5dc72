module

public import ProjectiveFaces.Projection.Defs

/-!
# The supports through a point cut out the cone over a line face missing it

First paragraph of the proof of Proposition 3.2. Let `p` be an extreme point of `K` and `B` a
line face missing `p`. For each line face `G ∋ p` the exposing functional `h G` restricts on `E_B`
to a support of `C_B` vanishing exactly along the ray of `G ∩ B`. These supports cut out `C_B` in
`E_B` (`cutOut`): a segment from a relative interior vector to an exterior vector leaves the cone
at a boundary vector, where one of the supports vanishes. Consequently `W_p ∩ E_B = 0` by
pointedness (`centreSpace_inf_eq_bot`).
-/

@[expose] public section

namespace ProjectiveFaces.Projection

open Set Module
open ProjectiveFaces.Incidence (IsFaceOf IsLineFace PlaneFaces)
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.CompactLines

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem mem_centreSpace {K : Set V} {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} {p : V} {z : ℝ × V} :
    z ∈ centreSpace K h p ↔ z ∈ spanLift K ∧ ∀ G, IsLineFace K G → p ∈ G → h G z = 0 := by
  simp only [centreSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  exact and_congr Iff.rfl ⟨fun H G hG hp => H G ⟨hG, hp⟩, fun H G hG => H G hG.1 hG.2⟩

/-- Along a ray from a point `c` of a convex set, membership at parameter `s` gives membership
at every parameter in `[0, s]`. -/
theorem mem_of_le_param {B : Set V} (hB : Convex ℝ B) {c v : V} (hc : c ∈ B) {s θ : ℝ}
    (hs : c + s • v ∈ B) (hθ : 0 ≤ θ) (hθs : θ ≤ s) : c + θ • v ∈ B := by
  rcases hθ.eq_or_lt with rfl | hθ
  · simpa using hc
  have hs0 : 0 < s := hθ.trans_le hθs
  have hmem := hB hc hs (a := 1 - θ / s) (b := θ / s)
    (by rw [sub_nonneg, div_le_one hs0]; exact hθs) (div_nonneg hθ.le hs0.le) (by ring)
  convert hmem using 1
  rw [smul_add, smul_smul, div_mul_cancel₀ _ hs0.ne']
  module

/-- A segment from a relative interior point `c` of a compact convex set to a point `y` of its
affine hull outside it crosses the relative boundary strictly between `c` and `y`. -/
theorem exists_frontier_on_segment {B : Set V} (hBc : IsCompact B) (hB : Convex ℝ B) {c y : V}
    (hc : c ∈ intrinsicInterior ℝ B) (hy : y ∈ affineSpan ℝ B) (hyB : y ∉ B) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ c + θ • (y - c) ∈ intrinsicFrontier ℝ B := by
  have hcB : c ∈ B := intrinsicInterior_subset hc
  have hcA : c ∈ affineSpan ℝ B := subset_affineSpan ℝ B hcB
  set S : Set ℝ := Icc 0 1 ∩ (fun θ : ℝ => c + θ • (y - c)) ⁻¹' B with hS
  have hScpt : IsCompact S := by
    refine isCompact_Icc.inter_right (hBc.isClosed.preimage ?_)
    fun_prop
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa using hcB⟩
  have hbdd : BddAbove S := ⟨1, fun θ hθ => hθ.1.2⟩
  set θ := sSup S
  have hθS : θ ∈ S := hScpt.sSup_mem ⟨0, h0S⟩
  have hy1 : ∀ s : ℝ, 1 ≤ s → c + s • (y - c) ∈ B → False := by
    intro s hs hmem
    exact hyB (by simpa using mem_of_le_param hB hcB hmem zero_le_one hs)
  -- θ > 0
  have hx' : (AffineMap.lineMap y c (2 : ℝ) : V) ∈ affineSpan ℝ B :=
    AffineMap.lineMap_mem _ hy hcA
  obtain ⟨ε, hε, hεB⟩ := ProjectiveFaces.Faces.extend_past_intrinsicInterior hc hx'
  have hεB' : c + ε • (y - c) ∈ B := by
    convert hεB using 2
    rw [AffineMap.lineMap_apply_module]
    module
  have hθpos : 0 < θ := by
    have hmin : min ε (1 / 2) ∈ S := by
      refine ⟨⟨le_min hε.le (by norm_num), (min_le_right _ _).trans (by norm_num)⟩, ?_⟩
      exact mem_of_le_param hB hcB hεB' (le_min hε.le (by norm_num)) (min_le_left _ _)
    exact (lt_min hε (by norm_num)).trans_le (le_csSup hbdd hmin)
  have hθ1 : θ < 1 := by
    rcases hθS.1.2.lt_or_eq with h | h
    · exact h
    · exact (hy1 θ h.ge hθS.2).elim
  refine ⟨θ, hθpos, hθ1, ?_⟩
  set x := c + θ • (y - c)
  have hxB : x ∈ B := hθS.2
  have hxI : x ∉ intrinsicInterior ℝ B := by
    intro hxI
    obtain ⟨δ, hδ, hδB⟩ := ProjectiveFaces.Faces.extend_past_intrinsicInterior hxI hcA
    have hδB' : c + ((1 + δ) * θ) • (y - c) ∈ B := by
      convert hδB using 1
      simp only [x]
      module
    rcases le_or_gt 1 ((1 + δ) * θ) with h | h
    · exact hy1 _ h hδB'
    · have hmem : (1 + δ) * θ ∈ S := ⟨⟨by positivity, h.le⟩, hδB'⟩
      have := le_csSup hbdd hmem
      nlinarith
  rw [← closure_sdiff_intrinsicInterior]
  exact ⟨subset_closure hxB, hxI⟩

section Plane

variable {K : Set V} (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
  {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h)
include hK hcv hP hh

omit hK hcv hP in
/-- `h G` vanishes at the lift of a point of `G`. -/
theorem exposing_zero {G : Set V} (hG : IsLineFace K G) {x : V} (hx : x ∈ G) :
    h G (liftPt x) = 0 :=
  (((hh G hG).2 (liftPt x)).2 (liftPt_mem_liftCone hx)).2

omit hK hcv hP in
/-- `h G` is nonnegative at lifts of points of `K`. -/
theorem exposing_nonneg {G : Set V} (hG : IsLineFace K G) {x : V} (hx : x ∈ K) :
    0 ≤ h G (liftPt x) :=
  (hh G hG).1 _ (liftPt_mem_liftCone hx)

/-- At the lift of a relative interior point of a line face `B`, the exposing functional of any
other line face is strictly positive. -/
theorem exposing_pos_of_intrinsicInterior {B G : Set V} (hB : IsLineFace K B)
    (hG : IsLineFace K G) (hGB : G ≠ B) {c : V} (hc : c ∈ intrinsicInterior ℝ B) :
    0 < h G (liftPt c) := by
  have hcB : c ∈ B := intrinsicInterior_subset hc
  refine (exposing_nonneg hh hG (lf_subset hB hcB)).lt_of_ne fun h0 => ?_
  have hcG : c ∈ G := by
    have := ((hh G hG).2 (liftPt c)).1 ⟨liftPt_mem_liftCone (lf_subset hB hcB), h0.symm⟩
    exact mem_of_smul_liftPt_mem (lf_convex hG) one_pos (by simpa using this)
  obtain ⟨hint, hm⟩ := meet_spec hP.lineAxioms hG hB hGB
  have hcm : c = meet G B := by
    have : c ∈ G ∩ B := ⟨hcG, hcB⟩
    rwa [hint] at this
  have hfr := (ProjectiveFaces.PlaneTopology.lineFace_frontier hK hcv hP hB).1
  have hcF : c ∈ intrinsicFrontier ℝ B := by
    rw [hfr]; exact ⟨hcB, hcm ▸ hm⟩
  rw [← closure_sdiff_intrinsicInterior] at hcF
  exact hcF.2 hc

/-- **Cut-out (positive height).** Let `p` be an extreme point and `B` a line face missing it. An
element `z` of `E_B` of positive height on which every `h G`, `G ∋ p`, is nonnegative lies in
`C_B`. -/
theorem cutOut_pos {p : V} (hp : p ∈ K.extremePoints ℝ) {B : Set V} (hB : IsLineFace K B)
    (hpB : p ∉ B) {z : ℝ × V} (hz : z ∈ spanLift B)
    (hpos : ∀ G, IsLineFace K G → p ∈ G → 0 ≤ h G z) (hz1 : 0 < z.1) : z ∈ liftCone B := by
  have hA := hP.lineAxioms
  set y := z.1⁻¹ • z.2
  have hzy : z = z.1 • liftPt y := by
    ext <;> simp [y, liftPt, smul_smul, hz1.ne']
  by_cases hyB : y ∈ B
  · rw [hzy]; exact smul_liftPt_mem hz1.le hyB
  exfalso
  have hyA : y ∈ affineSpan ℝ B := by
    apply mem_affineSpan_of_liftPt_mem_span
    have : liftPt y = z.1⁻¹ • z := by
      ext <;> simp [y, liftPt, hz1.ne']
    rw [this]; exact Submodule.smul_mem _ _ hz
  obtain ⟨c, hc⟩ := Set.Nonempty.intrinsicInterior (lf_convex hB) (lf_nonempty hB)
  obtain ⟨θ, hθ0, hθ1, hxF⟩ :=
    exists_frontier_on_segment (lf_isCompact hB hK) (lf_convex hB) hc hyA hyB
  set x := c + θ • (y - c)
  have hfr := (ProjectiveFaces.PlaneTopology.lineFace_frontier hK hcv hP hB).1
  rw [hfr] at hxF
  have hxp : x ≠ p := fun e => hpB (e ▸ hxF.1)
  obtain ⟨hG, hpG, hxG⟩ := join_spec hK hA hp hxF.2 hxp.symm
  set G := (join K p x : Set V)
  have hGB : G ≠ B := fun e => hpB (e ▸ hpG)
  have hcpos := exposing_pos_of_intrinsicInterior hK hcv hP hh hB hG hGB hc
  have hx0 := exposing_zero hh hG hxG
  have hlin : liftPt x = (1 - θ) • liftPt c + θ • liftPt y := by
    ext
    · simp [liftPt]
    · simp only [liftPt, Prod.snd_add, Prod.smul_snd, x]; module
  rw [hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hx0
  have hyneg : h G (liftPt y) < 0 := by nlinarith
  have := hpos G hG hpG
  rw [hzy, map_smul, smul_eq_mul] at this
  nlinarith

/-- **Cut-out.** Let `p` be an extreme point and `B` a line face missing it. The functionals `h G`,
`G ∋ p`, cut out `C_B` in `E_B`. -/
theorem cutOut {p : V} (hp : p ∈ K.extremePoints ℝ) {B : Set V} (hB : IsLineFace K B)
    (hpB : p ∉ B) {z : ℝ × V} (hz : z ∈ spanLift B)
    (hpos : ∀ G, IsLineFace K G → p ∈ G → 0 ≤ h G z) : z ∈ liftCone B := by
  have hA := hP.lineAxioms
  rcases lt_trichotomy 0 z.1 with hz1 | hz1 | hz1
  · exact cutOut_pos hK hcv hP hh hp hB hpB hz hpos hz1
  all_goals
    obtain ⟨c, hc⟩ := Set.Nonempty.intrinsicInterior (lf_convex hB) (lf_nonempty hB)
    have hcB : c ∈ B := intrinsicInterior_subset hc
    have hwt : ∀ t : ℝ, 0 ≤ t → 0 < 1 + t * z.1 → liftPt c + t • z ∈ liftCone B := by
      intro t ht ht1
      refine cutOut_pos hK hcv hP hh hp hB hpB ?_ ?_ (by simpa using ht1)
      · exact Submodule.add_mem _ (Submodule.subset_span (mem_image_of_mem _ hcB))
          (Submodule.smul_mem _ _ hz)
      · intro G hG hpG
        rw [map_add, map_smul, smul_eq_mul]
        exact add_nonneg (exposing_nonneg hh hG (lf_subset hB hcB))
          (mul_nonneg ht (hpos G hG hpG))
  · -- height zero: the direction is bounded, hence zero
    have hz2 : z.2 = 0 := by
      by_contra hne
      obtain ⟨R, hR⟩ := (lf_isCompact hB hK).isBounded.subset_closedBall 0
      have hn : 0 < ‖z.2‖ := norm_pos_iff.2 hne
      set t := (R + ‖c‖ + 1) / ‖z.2‖
      have ht : 0 ≤ t := by
        have : 0 ≤ R := le_trans (norm_nonneg _) (by simpa using hR hcB)
        positivity
      have hmem := hwt t ht (by rw [← hz1]; simp)
      have hpt : c + t • z.2 ∈ B := by
        have := mem_of_smul_liftPt_mem (lf_convex hB) one_pos (w := c + t • z.2)
          (by convert hmem using 1; ext <;> simp [liftPt, ← hz1])
        exact this
      have h1 := hR hpt
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      have h2 : ‖t • z.2‖ ≤ ‖c + t • z.2‖ + ‖c‖ := by
        calc ‖t • z.2‖ = ‖(c + t • z.2) - c‖ := by simp
          _ ≤ ‖c + t • z.2‖ + ‖c‖ := norm_sub_le _ _
      rw [norm_smul, Real.norm_of_nonneg ht, div_mul_cancel₀ _ hn.ne'] at h2
      linarith
    have : z = 0 := Prod.ext hz1.symm hz2
    rw [this]; exact (liftCone B).zero_mem
  · -- negative height: the closed cone contains a vector of height zero on the segment
    exfalso
    set T := -(z.1)⁻¹
    have hT : 0 < T := by simp only [T]; exact neg_pos.2 (inv_lt_zero.2 hz1)
    have hclosed := liftCone_isClosed (lf_isCompact hB hK) (lf_convex hB)
    set f : ℝ → ℝ × V := fun t => liftPt c + t • z
    have hsub : f '' Ico 0 T ⊆ (liftCone B : Set (ℝ × V)) := by
      rintro _ ⟨t, ht, rfl⟩
      refine hwt t ht.1 ?_
      have : t * z.1 > T * z.1 := mul_lt_mul_of_neg_right ht.2 hz1
      have hTz : T * z.1 = -1 := by simp only [T]; rw [neg_mul, inv_mul_cancel₀ hz1.ne]
      linarith
    have hfT : f T ∈ (liftCone B : Set (ℝ × V)) := by
      have hcont : Continuous f := by fun_prop
      have : T ∈ closure (Ico 0 T) := by rw [closure_Ico hT.ne]; exact ⟨hT.le, le_rfl⟩
      exact hclosed.closure_subset_iff.2 hsub (map_mem_closure hcont this (mapsTo_image _ _))
    have hf0 : f T = 0 := by
      refine eq_zero_of_fst_eq_zero (lf_convex hB) hfT ?_
      simp only [f, T, Prod.fst_add, Prod.smul_fst, liftPt_fst, smul_eq_mul]
      rw [neg_mul, inv_mul_cancel₀ hz1.ne]; ring
    obtain ⟨G, hG, hpG⟩ := hA.exists_line_of_mem hp
    have hGB : G ≠ B := fun e => hpB (e ▸ hpG)
    have hcpos := exposing_pos_of_intrinsicInterior hK hcv hP hh hB hG hGB hc
    have := congrArg (h G) hf0
    simp only [f, map_add, map_smul, smul_eq_mul, map_zero] at this
    nlinarith [hpos G hG hpG]

/-- **`W_p ∩ E_B = 0`.** For an extreme point `p` and a line face `B` missing it. -/
theorem centreSpace_inf_eq_bot {p : V} (hp : p ∈ K.extremePoints ℝ) {B : Set V}
    (hB : IsLineFace K B) (hpB : p ∉ B) : spanLift B ⊓ centreSpace K h p = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [Submodule.mem_inf, mem_centreSpace] at hz
  obtain ⟨hzB, -, hzW⟩ := hz
  have h1 := cutOut hK hcv hP hh hp hB hpB hzB (fun G hG hpG => (hzW G hG hpG).ge)
  have h2 := cutOut hK hcv hP hh hp hB hpB (Submodule.neg_mem _ hzB)
    (fun G hG hpG => by rw [map_neg, hzW G hG hpG, neg_zero])
  exact liftCone_salient (lf_convex hB) h1 h2

omit hh in
/-- Every extreme point is missed by some line face. -/
theorem exists_lineFace_not_mem {p : V} (hp : p ∈ K.extremePoints ℝ) :
    ∃ B, IsLineFace K B ∧ p ∉ B := by
  have hA := hP.lineAxioms
  obtain ⟨L, hL, hpL⟩ := hA.exists_line_of_mem hp
  obtain ⟨a, ha, b, hb, hab⟩ := hA.exists_two_of_isLineFace hK hcv hL
  obtain ⟨q, hq, hqp⟩ : ∃ q ∈ L ∩ K.extremePoints ℝ, q ≠ p := by
    by_cases hap : a = p
    · exact ⟨b, hb, fun e => hab (hap.trans e.symm)⟩
    · exact ⟨a, ha, hap⟩
  obtain ⟨s, hs, hsL⟩ := lf_exists_extremePoint_not_mem hL hK hcv
  have hqs : q ≠ s := fun e => hsL (e ▸ hq.1)
  obtain ⟨hB, hqB, hsB⟩ := join_spec hK hA hq.2 hs hqs
  refine ⟨_, hB, fun hpB => hsL ?_⟩
  have := hA.eq_of_mem hB hL hqp hqB hq.1 hpB hpL
  exact this ▸ hsB

end Plane

end ProjectiveFaces.Projection
