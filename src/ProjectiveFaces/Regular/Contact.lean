module

public import ProjectiveFaces.Regular.Defs
public import ProjectiveFaces.Faces.Support
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Smooth points as contact points of inscribed balls

Let `L` be a compact convex set in a finite-dimensional real normed space.

* `not_mem_intrinsicInterior_of_support`: a point with a supporting functional is not in the
  relative interior.
* `smoothAt_image`, `smoothAt_image_iff`: smoothness is invariant under linear isomorphisms.
* `exists_frontier_on_segment`: a segment from a point of `L` to a point of its affine hull outside
  `L` meets the relative boundary of `L` before its end.
* `smoothAt_of_ball`: in a Euclidean space, if the ball of radius `r` about `c`, intersected with
  the affine hull, lies in `L`, and `x` is a relative boundary point of `L` at distance `r` from
  `c`, then `x` is smooth on `L`: every supporting hyperplane of `L` at `x` also supports the ball,
  so it is the tangent hyperplane of the ball.
* `mem_closure_smoothAt`, `mem_closure_smoothAt_of_not_mem`: every relative boundary point of `L` is a
  limit of such contact points (take centres in the relative interior tending to the point and the
  largest inscribed balls about them).

The argument is the one in the proof of Lemma 3.4; smooth points of convex bodies are treated in
R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Section 2.2.
-/

@[expose] public section

namespace ProjectiveFaces.Regular

open Set Metric
open scoped RealInnerProductSpace

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A point with a supporting functional is not in the relative interior. -/
theorem not_mem_intrinsicInterior_of_support {L : Set V} {p : V} {f : V →ₗ[ℝ] ℝ}
    (hf : IsSupportAt L p f) : p ∉ intrinsicInterior ℝ L := by
  intro hp
  obtain ⟨hmin, y, hyL, hy⟩ := hf
  obtain ⟨ε, hε, hmem⟩ :=
    ProjectiveFaces.Faces.extend_past_intrinsicInterior hp (subset_affineSpan ℝ L hyL)
  have h := hmin _ hmem
  rw [map_add, map_smul, map_sub, smul_eq_mul] at h
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isSupportAt_image_iff (e : V ≃ₗ[ℝ] E) {L : Set V} {p : V} {f : E →ₗ[ℝ] ℝ} :
    IsSupportAt (e '' L) (e p) f ↔ IsSupportAt L p (f ∘ₗ (e : V →ₗ[ℝ] E)) := by
  simp [IsSupportAt]

/-- Smoothness is invariant under linear isomorphisms. -/
theorem smoothAt_image (e : V ≃ₗ[ℝ] E) {L : Set V} {p : V} (h : SmoothAt L p) :
    SmoothAt (e '' L) (e p) := by
  obtain ⟨hp, ⟨f, hf⟩, huniq⟩ := h
  refine ⟨mem_image_of_mem _ hp, ⟨f ∘ₗ (e.symm : E →ₗ[ℝ] V), ?_⟩, ?_⟩
  · rw [isSupportAt_image_iff]
    convert hf using 1
    ext x
    simp
  · intro g g' hg hg'
    rw [isSupportAt_image_iff] at hg hg'
    obtain ⟨c, hc, hcg⟩ := huniq _ _ hg hg'
    refine ⟨c, hc, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    simpa using hcg y hy

theorem smoothAt_image_iff (e : V ≃ₗ[ℝ] E) {L : Set V} {p : V} :
    SmoothAt (e '' L) (e p) ↔ SmoothAt L p := by
  refine ⟨fun h => ?_, smoothAt_image e⟩
  have := smoothAt_image e.symm h
  simpa [Set.image_image] using this

/-- A segment from a point `c` of a compact convex set `L` to a point `z` of its affine hull
outside `L` contains a point of `L` outside the relative interior, strictly before `z`. -/
theorem exists_frontier_on_segment {L : Set V} (hLc : IsCompact L) (hL : Convex ℝ L)
    {c z : V} (hc : c ∈ L) (hz : z ∈ affineSpan ℝ L) (hzL : z ∉ L) :
    ∃ t ∈ Ico (0 : ℝ) 1, c + t • (z - c) ∈ L ∧ c + t • (z - c) ∉ intrinsicInterior ℝ L := by
  set T := Icc (0 : ℝ) 1 ∩ (fun t : ℝ => c + t • (z - c)) ⁻¹' L with hTdef
  have hcont : Continuous fun t : ℝ => c + t • (z - c) := by fun_prop
  have hT : IsCompact T :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (hLc.isClosed.preimage hcont))
      inter_subset_left
  have h0 : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, by simpa using hc⟩
  obtain ⟨t, ⟨⟨ht0, ht1⟩, htL⟩, htmax⟩ := hT.exists_isMaxOn ⟨0, h0⟩ continuousOn_id
  have ht1' : t < 1 := by
    rcases ht1.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hzL
      have : c + t • (z - c) = z := by rw [h, one_smul]; abel
      rw [← this]
      exact htL
  refine ⟨t, ⟨ht0, ht1'⟩, htL, fun hI => ?_⟩
  set y := c + t • (z - c) with hy
  have hcA : c ∈ affineSpan ℝ L := subset_affineSpan ℝ L hc
  have hxA : (-1 : ℝ) • (z - c) + c ∈ affineSpan ℝ L := by
    have := AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ L) (-1 : ℝ) hz hcA hcA
    simpa [vsub_eq_sub, vadd_eq_add] using this
  obtain ⟨ε, hε, hmem⟩ := ProjectiveFaces.Faces.extend_past_intrinsicInterior hI hxA
  set δ := min ε ((1 - t) / (t + 1)) with hδ
  have hδpos : 0 < δ := lt_min hε (div_pos (by linarith) (by linarith))
  have hδε : δ ≤ ε := min_le_left _ _
  have hδt : δ ≤ (1 - t) / (t + 1) := min_le_right _ _
  have hmem' : y + (δ / ε) • ((y + ε • (y - ((-1 : ℝ) • (z - c) + c))) - y) ∈ L :=
    hL.add_smul_sub_mem htL hmem ⟨div_nonneg hδpos.le hε.le, (div_le_one hε).mpr hδε⟩
  have hkey : y + (δ / ε) • ((y + ε • (y - ((-1 : ℝ) • (z - c) + c))) - y) =
      c + (t + δ * (t + 1)) • (z - c) := by
    rw [hy]
    have : ε ≠ 0 := hε.ne'
    simp only [add_sub_cancel_left, smul_smul]
    rw [div_mul_cancel₀ δ this]
    module
  rw [hkey] at hmem'
  have hs1 : t + δ * (t + 1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hδt (by linarith : (0 : ℝ) ≤ t + 1)
    rw [div_mul_cancel₀ _ (by linarith : (t + 1) ≠ 0)] at this
    linarith
  have hsT : t + δ * (t + 1) ∈ T := ⟨⟨by positivity, hs1⟩, hmem'⟩
  have := htmax hsT
  simp only [mem_ofPred_eq, id] at this
  nlinarith [mul_pos hδpos (by linarith : (0 : ℝ) < t + 1)]

end Normed

section Euclidean

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- At a point `x` of `L` at distance `r > 0` from `c`, where the ball of radius `r` about `c`
in the affine hull lies in `L`, every supporting functional is a positive multiple of
`y ↦ ⟪c - x, y⟫` on differences of points of `L`. -/
theorem support_eq_of_ball {L : Set F} {c x : F} {r : ℝ} (hr : 0 < r) (hcL : c ∈ L)
    (hxL : x ∈ L) (hxc : ‖x - c‖ = r)
    (hball : ∀ z ∈ affineSpan ℝ L, dist z c < r → z ∈ L) {f : F →ₗ[ℝ] ℝ}
    (hf : IsSupportAt L x f) :
    ∃ α : ℝ, 0 < α ∧ ∀ y ∈ L, f y - f x = α * ⟪c - x, y - x⟫ := by
  obtain ⟨hmin, y₀, hy₀L, hy₀⟩ := hf
  set W := vectorSpan ℝ L
  let φ : W →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (f ∘ₗ W.subtype)
  set a' : W := (InnerProductSpace.toDual ℝ W).symm φ
  set a : F := (a' : F)
  have ha : ∀ w ∈ W, ⟪a, w⟫ = f w := by
    intro w hw
    have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := W) (x := ⟨w, hw⟩) (y := φ)
    rw [Submodule.coe_inner] at this
    simpa [φ] using this
  have hsub : ∀ y ∈ L, ∀ z ∈ L, y - z ∈ W := fun y hy z hz => by
    simpa using vsub_mem_vectorSpan ℝ hy hz
  have hu : x - c ∈ W := hsub x hxL c hcL
  -- `f (x - c) ≤ f w` for `w ∈ W` with `‖w‖ < r`
  have hball' : ∀ w ∈ W, ‖w‖ < r → f (x - c) ≤ f w := by
    intro w hw hwr
    have hmemA : w + c ∈ affineSpan ℝ L := by
      have := AffineSubspace.vadd_mem_of_mem_direction
        (by rwa [direction_affineSpan]) (subset_affineSpan ℝ L hcL)
      simpa [vadd_eq_add] using this
    have hmem := hball _ hmemA (by simpa [dist_eq_norm] using hwr)
    have := hmin _ hmem
    rw [map_sub]
    rw [map_add] at this
    linarith
  have haW : a ∈ W := a'.2
  have hpos : 0 < ⟪a, y₀ - x⟫ := by
    rw [ha _ (hsub y₀ hy₀L x hxL), map_sub]
    linarith
  have ha0 : a ≠ 0 := by
    rintro h
    rw [h, inner_zero_left] at hpos
    exact lt_irrefl _ hpos
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  -- `⟪a, x - c⟫ ≤ -r ‖a‖`
  have hle : ∀ s, 0 < s → s < r → ⟪a, x - c⟫ ≤ -(s * ‖a‖) := by
    intro s hs hsr
    have hw : -(s / ‖a‖) • a ∈ W := W.smul_mem _ haW
    have hnw : ‖-(s / ‖a‖) • a‖ = s := by
      rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (div_pos hs hna),
        div_mul_cancel₀ _ hna.ne']
    have := hball' _ hw (by rw [hnw]; exact hsr)
    rw [← ha _ hu, ← ha _ hw, inner_smul_right, real_inner_self_eq_norm_sq] at this
    have e2 : -(s / ‖a‖) * ‖a‖ ^ 2 = -(s * ‖a‖) := by field_simp
    linarith
  have hle' : ⟪a, x - c⟫ ≤ -(r * ‖a‖) := by
    by_contra hcon
    push Not at hcon
    set q := -⟪a, x - c⟫ / ‖a‖
    have hq : q < r := by
      rw [div_lt_iff₀ hna]
      linarith
    set s := max (r / 2) ((r + q) / 2)
    have hs0 : 0 < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hsr : s < r := max_lt (by linarith) (by linarith)
    have hqs : q < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h1 := hle s hs0 hsr
    have h2 : -⟪a, x - c⟫ = q * ‖a‖ := by
      simp only [q]
      field_simp
    nlinarith
  -- equality in Cauchy–Schwarz
  have hcx : ‖c - x‖ = r := by rw [norm_sub_rev]; exact hxc
  have heq : ⟪a, c - x⟫ = ‖a‖ * ‖c - x‖ := by
    apply le_antisymm (real_inner_le_norm _ _)
    have : ⟪a, c - x⟫ = -⟪a, x - c⟫ := by
      rw [← inner_neg_right, neg_sub]
    rw [this, hcx]
    linarith
  rw [inner_eq_norm_mul_iff_real, hcx] at heq
  have ha_eq : a = (‖a‖ / r) • (c - x) := by
    rw [div_eq_inv_mul, mul_smul, ← heq, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  refine ⟨‖a‖ / r, div_pos hna hr, fun y hy => ?_⟩
  have hin : ⟪a, y - x⟫ = (‖a‖ / r) * ⟪c - x, y - x⟫ := by
    conv_lhs => rw [ha_eq]
    rw [real_inner_smul_left]
  rw [← map_sub, ← ha _ (hsub y hy x hxL), hin]

/-- A contact point of an inscribed ball (in the affine hull) on the relative boundary is smooth. -/
theorem smoothAt_of_ball {L : Set F} (hL : Convex ℝ L) {c x : F} {r : ℝ} (hr : 0 < r)
    (hcL : c ∈ L) (hxL : x ∈ L) (hxI : x ∉ intrinsicInterior ℝ L) (hxc : ‖x - c‖ = r)
    (hball : ∀ z ∈ affineSpan ℝ L, dist z c < r → z ∈ L) : SmoothAt L x := by
  refine ⟨hxL, ProjectiveFaces.Faces.exists_support_of_not_mem_intrinsicInterior hL hxL hxI,
    fun f g hf hg => ?_⟩
  obtain ⟨α, hα, hfα⟩ := support_eq_of_ball hr hcL hxL hxc hball hf
  obtain ⟨β, hβ, hgβ⟩ := support_eq_of_ball hr hcL hxL hxc hball hg
  refine ⟨β / α, div_pos hβ hα, fun y hy => ?_⟩
  rw [hfα y hy, hgβ y hy]
  field_simp

/-- Every point of a compact convex set outside its relative interior is a limit of smooth
points (contact points of largest inscribed balls). -/
theorem mem_closure_smoothAt {L : Set F} (hLc : IsCompact L) (hL : Convex ℝ L) {p : F}
    (hpL : p ∈ L) (hpI : p ∉ intrinsicInterior ℝ L) : p ∈ closure {x | SmoothAt L x} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨c₀, hc₀⟩ := Set.Nonempty.intrinsicInterior hL ⟨p, hpL⟩
  have hc₀p : c₀ ≠ p := fun h => hpI (h ▸ hc₀)
  set D := dist c₀ p
  have hD : 0 < D := dist_pos.mpr hc₀p
  set t := min (1 / 2 : ℝ) (ε / (4 * D))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have htD : t * D ≤ ε / 4 := by
    calc t * D ≤ ε / (4 * D) * D := mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le
      _ = ε / 4 := by field_simp
  set c := t • c₀ + (1 - t) • p
  have hcseg : c ∈ openSegment ℝ c₀ p := ⟨t, 1 - t, ht0, by linarith, by ring, rfl⟩
  have hcI : c ∈ intrinsicInterior ℝ L :=
    hL.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hc₀
      (subset_intrinsicClosure hpL) hcseg
  have hcL : c ∈ L := intrinsicInterior_subset hcI
  have hcp : dist p c = t * D := by
    have : p - c = t • (p - c₀) := by simp only [c]; module
    rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, ← dist_eq_norm,
      dist_comm]
  -- the relative boundary
  have hclosedA : IsClosed (affineSpan ℝ L : Set F) := AffineSubspace.isClosed_of_finiteDimensional _
  have hFrc : IsCompact (intrinsicFrontier ℝ L) :=
    hLc.of_isClosed_subset (isClosed_intrinsicFrontier hclosedA)
      (intrinsicFrontier_subset hLc.isClosed)
  have hmemFr : ∀ y ∈ L, y ∉ intrinsicInterior ℝ L → y ∈ intrinsicFrontier ℝ L := by
    intro y hy hyI
    rw [← intrinsicClosure_sdiff_intrinsicInterior]
    exact ⟨subset_intrinsicClosure hy, hyI⟩
  have hFrI : ∀ y ∈ intrinsicFrontier ℝ L, y ∉ intrinsicInterior ℝ L := by
    intro y hy
    rw [← intrinsicClosure_sdiff_intrinsicInterior] at hy
    exact hy.2
  have hpFr := hmemFr p hpL hpI
  obtain ⟨x, hxFr, hxmin⟩ := hFrc.exists_isMinOn ⟨p, hpFr⟩
    ((continuous_id.dist continuous_const).continuousOn : ContinuousOn (fun y => dist y c) _)
  have hxL : x ∈ L := intrinsicFrontier_subset hLc.isClosed hxFr
  have hxI := hFrI x hxFr
  set r := dist x c
  have hxc_ne : x ≠ c := fun h => hxI (h ▸ hcI)
  have hr : 0 < r := dist_pos.mpr hxc_ne
  have hrp : r ≤ dist p c := hxmin hpFr
  have hball : ∀ z ∈ affineSpan ℝ L, dist z c < r → z ∈ L := by
    intro z hz hzr
    by_contra hzL
    obtain ⟨s, ⟨hs0, hs1⟩, hsL, hsI⟩ := exists_frontier_on_segment hLc hL hcL hz hzL
    have h1 : dist x c ≤ dist (c + s • (z - c)) c := hxmin (hmemFr _ hsL hsI)
    have h2 : dist (c + s • (z - c)) c = s * dist z c := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0,
        dist_eq_norm]
    rw [h2] at h1
    have : s * dist z c ≤ dist z c := by
      have := dist_nonneg (x := z) (y := c)
      nlinarith
    linarith
  refine ⟨x, smoothAt_of_ball hL hr hcL hxL hxI (by rw [← dist_eq_norm]) hball, ?_⟩
  calc dist p x ≤ dist p c + dist c x := dist_triangle _ _ _
    _ = dist p c + r := by rw [dist_comm c x]
    _ ≤ 2 * (t * D) := by linarith
    _ < ε := by linarith

end Euclidean

section Transfer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Every point of a compact convex set outside its relative interior is a limit of smooth
points. -/
theorem mem_closure_smoothAt_of_not_mem {L : Set V} (hLc : IsCompact L) (hL : Convex ℝ L)
    {p : V} (hpL : p ∈ L) (hpI : p ∉ intrinsicInterior ℝ L) :
    p ∈ closure {x | SmoothAt L x} := by
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := toEuclidean
  set L' := e.toLinearEquiv '' L
  have hL'c : IsCompact L' := hLc.image e.continuous
  have hL'cv : Convex ℝ L' := by
    exact hL.linear_image e.toLinearEquiv.toLinearMap
  obtain ⟨f, hf⟩ := ProjectiveFaces.Faces.exists_support_of_not_mem_intrinsicInterior hL hpL hpI
  have hf' : IsSupportAt L' (e.toLinearEquiv p) (f ∘ₗ (e.toLinearEquiv.symm : _ →ₗ[ℝ] V)) := by
    rw [isSupportAt_image_iff]
    convert (show IsSupportAt L p f from hf) using 1
    ext y
    simp
  have hcl := mem_closure_smoothAt hL'c hL'cv (mem_image_of_mem _ hpL)
    (not_mem_intrinsicInterior_of_support hf')
  have hcont : Continuous e.symm := e.symm.continuous
  have := mem_closure_image hcont.continuousAt hcl
  rw [show e.symm (e.toLinearEquiv p) = p by simp] at this
  refine closure_mono ?_ this
  rintro _ ⟨x, hx, rfl⟩
  have h := smoothAt_image e.toLinearEquiv.symm hx
  simpa [L', Set.image_image] using h

end Transfer

end ProjectiveFaces.Regular
