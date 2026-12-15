module

public import ProjectiveFaces.SupportIncidence.Main

/-!
# A triangle: non-vacuity of the pyramid alternative

The triangle `K = conv{0, e₀, e₁} ⊆ ℝ²` is the pyramid with apex `0` over the segment
`B = [e₀, e₁]`. The segment is strictly convex (its relative boundary is its two endpoints) and has
a unique supporting hyperplane in its affine hull at each endpoint. So all hypotheses of the
pyramid statements hold together (`triangle_hyps`), and by `commonZeroIff` the triangle satisfies
conditions (i) and (ii) (`triangle_conditions`), while its extreme points are isolated.
-/

@[expose] public section

namespace ProjectiveFaces.SupportIncidence.Triangle

open Set Module ProjectiveFacesTargets ProjectiveFaces.SupportBase ProjectiveFaces.Pyramid
  ProjectiveFaces.SupportIncidence

/-- The first unit vector of `ℝ²`. -/
def b₀ : U 2 := Pi.single 0 1
/-- The second unit vector of `ℝ²`. -/
def b₁ : U 2 := Pi.single 1 1
/-- The base segment. -/
def Bseg : Set (U 2) := segment ℝ b₀ b₁
/-- The triangle. -/
def Ktri : Set (U 2) := convexHull ℝ (insert 0 Bseg)

theorem b₀_ne_b₁ : b₀ ≠ b₁ := by
  intro h
  have := congrFun h 0
  simp [b₀, b₁] at this

theorem mem_Bseg {y : U 2} : y ∈ Bseg ↔ ∃ θ ∈ Icc (0 : ℝ) 1, (1 - θ) • b₀ + θ • b₁ = y := by
  rw [Bseg, segment_eq_image]; rfl

theorem Bseg_compact : IsCompact Bseg := by
  rw [Bseg, ← convexHull_pair]
  exact Hull.compactHull ((Set.finite_singleton _).insert _).isCompact

/-- The endpoints of the segment are extreme points. -/
theorem endpoint_extreme {u v : U 2} {ℓ : U 2 →ₗ[ℝ] ℝ} (hu : ℓ u = 0) (hv : ℓ v = 1) :
    u ∈ (segment ℝ u v).extremePoints ℝ := by
  have hlev : {y ∈ segment ℝ u v | ℓ y = 0} = {u} := by
    ext y
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hy, hy0⟩
      rw [segment_eq_image] at hy
      obtain ⟨θ, -, rfl⟩ := hy
      simp only [map_add, map_smul, hu, hv, smul_eq_mul] at hy0
      have : θ = 0 := by linarith
      simp [this]
    · intro hy; rw [hy]; exact ⟨left_mem_segment ℝ u v, hu⟩
  have hext := Faces.isExtreme_level (K := segment ℝ u v) ℓ (c := 0) fun y hy => by
    rw [segment_eq_image] at hy
    obtain ⟨θ, hθ, rfl⟩ := hy
    simp only [map_add, map_smul, hu, hv, smul_eq_mul]
    linarith [hθ.1]
  rw [hlev] at hext
  exact isExtreme_singleton.1 hext

theorem b₀_extreme : b₀ ∈ Bseg.extremePoints ℝ :=
  endpoint_extreme (ℓ := LinearMap.proj 1) (by simp [b₀]) (by simp [b₁])

theorem b₁_extreme : b₁ ∈ Bseg.extremePoints ℝ := by
  rw [Bseg, segment_symm]
  exact endpoint_extreme (ℓ := LinearMap.proj 0) (by simp [b₁]) (by simp [b₀])

/-- The relative boundary of the segment is its pair of endpoints. -/
theorem frontier_subset : intrinsicFrontier ℝ Bseg ⊆ {b₀, b₁} := by
  intro x hx
  have hxB : x ∈ Bseg := intrinsicFrontier_subset_of_closed Bseg_compact.isClosed hx
  obtain ⟨F, hFc, hF, hxF, hFB⟩ := Faces.exists_face_of_mem_intrinsicFrontier
    (convex_segment b₀ b₁) hxB hx
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := mem_Bseg.1 hxB
  rcases h0.lt_or_eq with h0 | h0
  · rcases h1.lt_or_eq with h1 | h1
    · exfalso
      have hop : (1 - θ) • b₀ + θ • b₁ ∈ openSegment ℝ b₀ b₁ := by
        rw [openSegment_eq_image]; exact ⟨θ, ⟨h0, h1⟩, rfl⟩
      have hb₀ := hF.2 (left_mem_segment ℝ b₀ b₁) (right_mem_segment ℝ b₀ b₁) hxF hop
      have hb₁ := hF.2 (right_mem_segment ℝ b₀ b₁) (left_mem_segment ℝ b₀ b₁) hxF
        (by rw [openSegment_symm]; exact hop)
      exact hFB (Subset.antisymm hF.1 (hFc.segment_subset hb₀ hb₁))
    · right; simp [h1]
  · left; simp [← h0]

theorem strictBody : IsStrictBody Bseg := by
  refine ⟨Bseg_compact, convex_segment _ _, CompactLines.one_le_finrank_vectorSpan
    (left_mem_segment ℝ b₀ b₁) (right_mem_segment ℝ b₀ b₁) b₀_ne_b₁, fun x hx => ?_⟩
  rcases frontier_subset hx with rfl | rfl
  · exact b₀_extreme
  · exact b₁_extreme

/-- Two affine functions vanishing at the endpoint `u` of a segment `[u, v]` are proportional on it. -/
theorem unique_endpoint {u v : U 2} {g g' : ℝ × U 2}
    (hg0 : affEval g u = 0) (hgne : ∃ y ∈ segment ℝ u v, affEval g y ≠ 0)
    (hg0' : affEval g' u = 0) :
    ∃ t : ℝ, (affEval g v ≠ 0) ∧ ∀ y ∈ segment ℝ u v, affEval g' y = t * affEval g y := by
  have hlin : ∀ (h : ℝ × U 2), affEval h u = 0 → ∀ y ∈ segment ℝ u v,
      ∃ θ : ℝ, affEval h y = θ * affEval h v ∧ ∀ h' : ℝ × U 2, affEval h' u = 0 →
        affEval h' y = θ * affEval h' v := by
    intro h hu y hy
    rw [segment_eq_image] at hy
    obtain ⟨θ, -, rfl⟩ := hy
    refine ⟨θ, by rw [affEval_comb, hu]; ring, fun h' hu' => by rw [affEval_comb, hu']; ring⟩
  have hv : affEval g v ≠ 0 := by
    obtain ⟨y, hy, hy0⟩ := hgne
    obtain ⟨θ, hθ, -⟩ := hlin g hg0 y hy
    intro h
    rw [hθ, h, mul_zero] at hy0
    exact hy0 rfl
  refine ⟨affEval g' v / affEval g v, hv, fun y hy => ?_⟩
  obtain ⟨θ, hθ, hθ'⟩ := hlin g hg0 y hy
  rw [hθ' g' hg0', hθ]
  field_simp

theorem uniqueSupports : UniqueSupports Bseg := by
  intro x hx g g' hg hgx hgne hg' hg'x hg'ne
  have key : ∀ {u v : U 2}, Bseg = segment ℝ u v → affEval g u = 0 → affEval g' u = 0 →
      ∃ t : ℝ, 0 < t ∧ ∀ y ∈ Bseg, affEval g' y = t * affEval g y := by
    intro u v hB hu hu'
    rw [hB] at hg hgne hg' hg'ne ⊢
    obtain ⟨t, hv, ht⟩ := unique_endpoint hu hgne hu'
    obtain ⟨-, hv', -⟩ := unique_endpoint hu' hg'ne hu
    have hgv : 0 < affEval g v := (hg v (right_mem_segment ℝ u v)).lt_of_ne (Ne.symm hv)
    have hg'v : 0 < affEval g' v := (hg' v (right_mem_segment ℝ u v)).lt_of_ne (Ne.symm hv')
    refine ⟨t, ?_, ht⟩
    have := ht v (right_mem_segment ℝ u v)
    have ht0 : t = affEval g' v / affEval g v := by field_simp; linarith
    rw [ht0]; exact div_pos hg'v hgv
  rcases frontier_subset hx with rfl | rfl
  · exact key rfl hgx hg'x
  · exact key (by rw [Bseg, segment_symm]) hgx hg'x

/-- The apex `0` is off the affine hull of the base. -/
theorem apex_off : (0 : U 2) ∉ affineSpan ℝ Bseg := by
  set s : ℝ × U 2 := coefLin (-1) (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)
  have hs : ∀ y, affEval s y = -1 + (y 0 + y 1) := fun y => by
    rw [affEval_coefLin]; rfl
  have hle : affineSpan ℝ Bseg ≤ AffineSubspace.comap (affMap s) (affineSpan ℝ {(0 : ℝ)}) := by
    refine affineSpan_le.2 fun y hy => ?_
    rw [SetLike.mem_coe, AffineSubspace.mem_comap, AffineSubspace.mem_affineSpan_singleton,
      affMap_apply, hs]
    obtain ⟨θ, -, rfl⟩ := mem_Bseg.1 hy
    simp [b₀, b₁]
  intro h0
  have := hle h0
  rw [AffineSubspace.mem_comap, AffineSubspace.mem_affineSpan_singleton, affMap_apply, hs] at this
  simp at this

theorem isPyramid : IsPyramid Ktri Bseg 0 := ⟨apex_off, rfl⟩

theorem full : affineSpan ℝ Ktri = ⊤ := by
  have h0 : (0 : U 2) ∈ Ktri := subset_convexHull ℝ _ (mem_insert _ _)
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ ⟨0, h0⟩]
  have h1 : b₀ ∈ Ktri := subset_convexHull ℝ _ (mem_insert_of_mem _ (left_mem_segment ℝ _ _))
  have h2 : b₁ ∈ Ktri := subset_convexHull ℝ _ (mem_insert_of_mem _ (right_mem_segment ℝ _ _))
  have v1 : b₀ ∈ vectorSpan ℝ Ktri := by simpa using vsub_mem_vectorSpan ℝ h1 h0
  have v2 : b₁ ∈ vectorSpan ℝ Ktri := by simpa using vsub_mem_vectorSpan ℝ h2 h0
  refine eq_top_iff.2 fun v _ => ?_
  have hv : v = v 0 • b₀ + v 1 • b₁ := by
    funext i; fin_cases i <;> simp [b₀, b₁]
  rw [hv]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ v1) (Submodule.smul_mem _ _ v2)

theorem compact : IsCompact Ktri := Hull.compactHull (Bseg_compact.insert 0)

/-- All hypotheses of the pyramid statements hold together for the triangle. -/
theorem triangle_hyps : ∃ c : U 2, IsCompact Ktri ∧ Convex ℝ Ktri ∧ affineSpan ℝ Ktri = ⊤ ∧
    c ∈ interior Ktri ∧ IsStrictBody Bseg ∧ IsPyramid Ktri Bseg 0 ∧ UniqueSupports Bseg := by
  obtain ⟨c, hc⟩ := (Convex.interior_nonempty_iff_affineSpan_eq_top (convex_convexHull ℝ _)).2 full
  exact ⟨c, compact, convex_convexHull ℝ _, full, hc, strictBody, isPyramid, uniqueSupports⟩

/-- The triangle satisfies conditions (i) and (ii), through the pyramid alternative. -/
theorem triangle_conditions : ∃ c : U 2, c ∈ interior Ktri ∧
    SharedZeros Ktri c ∧ OneCommonZero Ktri c := by
  obtain ⟨c, hKc, hcv, hfull, hc, hB, hP, hU⟩ := triangle_hyps
  exact ⟨c, hc, (commonZeroIff hKc hcv hfull (by norm_num) hc).2 (Or.inr ⟨_, _, hB, hP, hU⟩)⟩

end ProjectiveFaces.SupportIncidence.Triangle
