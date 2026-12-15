module

public import ProjectiveFaces.Pyramid.Dichotomy
public import Mathlib.Analysis.Convex.Join

/-!
# Pyramids over strictly convex bodies satisfy the two incidence conditions

Let `K` be the pyramid over a strictly convex body `B` (compact, convex, of positive dimension,
relative boundary consisting of extreme points) with apex `a ∉ aff B`. Every point of `K` is
`(1 - θ) a + θ y` with `θ ∈ [0, 1]` and `y ∈ B`, and a linear functional equal to `c` on `B` and
`c + 1` at `a` reads off `1 - θ`.

* The base `B` is an exposed face of `K`.
* For an extreme point `b` of `B`, the segment `[a, b]` is an exposed face of `K`: a supporting
  functional of `B` at `b` vanishes on `B` only at `b`, since `B` is strictly convex, and extends
  to `K` with value zero at the apex direction.
* The maximal proper faces of `K` are exactly `B` and the segments `[a, b]`, `b` extreme in `B`.

Hence midpoints of distinct extreme points lie in proper faces, so in the relative boundary, and
two distinct maximal proper faces meet in one point: `B ∩ [a, b] = {b}` and
`[a, b] ∩ [a, b'] = {a}`.
-/

@[expose] public section

open Set Module

namespace ProjectiveFaces.Pyramid

open ProjectiveFaces.Incidence (IsFaceOf IsPointFace IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- A set of positive dimension has a second point besides any given one. -/
theorem exists_ne_of_one_le_finrank {B : Set V} (hN : 1 ≤ finrank ℝ (vectorSpan ℝ B)) {b : V}
    (hb : b ∈ B) : ∃ b' ∈ B, b' ≠ b := by
  by_contra h
  push Not at h
  have : B = {b} := Set.eq_singleton_iff_unique_mem.mpr ⟨hb, h⟩
  rw [this, vectorSpan_singleton, finrank_bot] at hN
  exact absurd hN (by norm_num)

omit [FiniteDimensional ℝ V] in
/-- A set of positive dimension is nonempty. -/
theorem nonempty_of_one_le_finrank {B : Set V} (hN : 1 ≤ finrank ℝ (vectorSpan ℝ B)) :
    B.Nonempty := by
  rcases B.eq_empty_or_nonempty with h | h
  · rw [h, vectorSpan_empty, finrank_bot] at hN
    exact absurd hN (by norm_num)
  · exact h

/-- An extreme point of a set of positive dimension is not a relative interior point. -/
theorem not_mem_intrinsicInterior_of_extreme {B : Set V} (hN : 1 ≤ finrank ℝ (vectorSpan ℝ B))
    {b : V} (hb : b ∈ B.extremePoints ℝ) : b ∉ intrinsicInterior ℝ B := by
  intro hbI
  obtain ⟨b', hb'B, hb'b⟩ := exists_ne_of_one_le_finrank hN hb.1
  obtain ⟨ε, hε, hmem⟩ :=
    ProjectiveFaces.Faces.extend_past_intrinsicInterior hbI (subset_affineSpan ℝ B hb'B)
  have hseg := ProjectiveFaces.Faces.mem_openSegment_extend (x := b') (y := b) hε
  exact hb'b ((mem_extremePoints.mp hb).2 b' hb'B _ hmem hseg).1

omit [FiniteDimensional ℝ V] in
/-- A linear functional constant `c` on `B` and equal to `c + 1` at a point outside `aff B`. -/
theorem exists_height {B : Set V} (hBne : B.Nonempty) {a : V} (ha : a ∉ affineSpan ℝ B) :
    ∃ (ℓ : V →ₗ[ℝ] ℝ) (c : ℝ), (∀ y ∈ B, ℓ y = c) ∧ ℓ a = c + 1 := by
  obtain ⟨b0, hb0⟩ := hBne
  have hdir : a - b0 ∉ vectorSpan ℝ B := by
    intro h
    apply ha
    have := AffineSubspace.vadd_mem_of_mem_direction
      (by rwa [direction_affineSpan] : a - b0 ∈ (affineSpan ℝ B).direction)
      (subset_affineSpan ℝ B hb0)
    simpa [vadd_eq_add] using this
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem hdir
  refine ⟨(f (a - b0))⁻¹ • f, (f (a - b0))⁻¹ * f b0, ?_, ?_⟩
  · intro y hy
    have h0 : f (y - b0) = 0 := hker (vsub_mem_vectorSpan ℝ hy hb0)
    rw [map_sub, sub_eq_zero] at h0
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [h0]
  · have hfa : f a = f (a - b0) + f b0 := by rw [map_sub]; ring
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [hfa, mul_add, inv_mul_cancel₀ hf]
    ring

section Pyramid

variable {K B : Set V} {a : V}

/-- The base of a pyramid is nonempty. -/
theorem IsStrictBody.nonempty (hB : IsStrictBody B) : B.Nonempty :=
  nonempty_of_one_le_finrank hB.2.2.1

/-- Points of a pyramid: `x ∈ K` iff `x = (1 - θ) a + θ y` with `θ ∈ [0, 1]` and `y ∈ B`. -/
theorem mem_pyramid_iff (hB : IsStrictBody B) (hP : IsPyramid K B a) {x : V} :
    x ∈ K ↔ ∃ θ ∈ Icc (0 : ℝ) 1, ∃ y ∈ B, x = (1 - θ) • a + θ • y := by
  rw [hP.2, convexHull_insert hB.nonempty, hB.2.1.convexHull_eq, mem_convexJoin]
  constructor
  · rintro ⟨a', ha', y, hy, hx⟩
    rw [mem_singleton_iff] at ha'
    subst ha'
    rw [segment_eq_image] at hx
    obtain ⟨θ, hθ, rfl⟩ := hx
    exact ⟨θ, hθ, y, hy, rfl⟩
  · rintro ⟨θ, hθ, y, hy, rfl⟩
    refine ⟨a, mem_singleton a, y, hy, ?_⟩
    rw [segment_eq_image]
    exact ⟨θ, hθ, rfl⟩

theorem apex_mem (hB : IsStrictBody B) (hP : IsPyramid K B a) : a ∈ K :=
  (mem_pyramid_iff hB hP).mpr ⟨0, ⟨le_rfl, zero_le_one⟩, _, hB.nonempty.some_mem, by simp⟩

theorem base_subset (hB : IsStrictBody B) (hP : IsPyramid K B a) : B ⊆ K := fun y hy =>
  (mem_pyramid_iff hB hP).mpr ⟨1, ⟨zero_le_one, le_rfl⟩, y, hy, by simp⟩

omit [FiniteDimensional ℝ V] in
theorem apex_not_mem (hP : IsPyramid K B a) : a ∉ B := fun h =>
  hP.1 (subset_affineSpan ℝ B h)

omit [FiniteDimensional ℝ V] in
/-- The point `(1 - θ) a + θ y`, `0 < θ < 1`, lies in the open segment from `a` to `y`. -/
theorem mem_openSegment_param {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (y : V) :
    (1 - θ) • a + θ • y ∈ openSegment ℝ a y :=
  ⟨1 - θ, θ, by linarith, h0, by ring, rfl⟩

omit [FiniteDimensional ℝ V] in
/-- The height functional reads off the parameter. -/
theorem height_param {ℓ : V →ₗ[ℝ] ℝ} {c : ℝ} (hℓB : ∀ y ∈ B, ℓ y = c) (hℓa : ℓ a = c + 1)
    {θ : ℝ} {y : V} (hy : y ∈ B) : ℓ ((1 - θ) • a + θ • y) = c + (1 - θ) := by
  rw [map_add, map_smul, map_smul, hℓa, hℓB y hy, smul_eq_mul, smul_eq_mul]
  ring

/-- Uniqueness of the parameters. -/
theorem param_unique (hB : IsStrictBody B) (hP : IsPyramid K B a) {θ θ' : ℝ} {y y' : V}
    (hy : y ∈ B) (hy' : y' ∈ B) (h : (1 - θ) • a + θ • y = (1 - θ') • a + θ' • y') :
    θ = θ' ∧ (θ ≠ 0 → y = y') := by
  obtain ⟨ℓ, c, hℓB, hℓa⟩ := exists_height hB.nonempty hP.1
  have e := congrArg ℓ h
  rw [height_param hℓB hℓa hy, height_param hℓB hℓa hy'] at e
  have hθ : θ = θ' := by linarith
  refine ⟨hθ, fun hθ0 => ?_⟩
  subst hθ
  have h2 : θ • y = θ • y' := add_left_cancel h
  exact smul_right_injective V hθ0 h2

/-- A face of `K` containing `(1 - θ) a + θ y` with `θ > 0` contains `y`. -/
theorem base_mem_of_face (hB : IsStrictBody B) (hP : IsPyramid K B a) {F : Set V}
    (hF : IsExtreme ℝ K F) {θ : ℝ} {y : V} (hθ : θ ∈ Icc (0 : ℝ) 1) (hθ0 : θ ≠ 0) (hy : y ∈ B)
    (hx : (1 - θ) • a + θ • y ∈ F) : y ∈ F := by
  rcases eq_or_lt_of_le hθ.2 with h1 | h1
  · subst h1
    simpa using hx
  · exact hF.right_mem_of_mem_openSegment (apex_mem hB hP) (base_subset hB hP hy) hx
      (mem_openSegment_param (lt_of_le_of_ne hθ.1 (Ne.symm hθ0)) h1 y)

/-- The base is a proper face of the pyramid. -/
theorem base_isFace (hB : IsStrictBody B) (hP : IsPyramid K B a) :
    IsFaceOf K B ∧ B ≠ K := by
  obtain ⟨ℓ, c, hℓB, hℓa⟩ := exists_height hB.nonempty hP.1
  have hlow : ∀ x ∈ K, c ≤ ℓ x := by
    intro x hx
    obtain ⟨θ, hθ, y, hy, rfl⟩ := (mem_pyramid_iff hB hP).mp hx
    rw [height_param hℓB hℓa hy]
    linarith [hθ.2]
  have hlevel : {x ∈ K | ℓ x = c} = B := by
    ext x
    constructor
    · rintro ⟨hx, hxc⟩
      obtain ⟨θ, hθ, y, hy, rfl⟩ := (mem_pyramid_iff hB hP).mp hx
      rw [height_param hℓB hℓa hy] at hxc
      have : θ = 1 := by linarith
      subst this
      simpa using hy
    · intro hx
      exact ⟨base_subset hB hP hx, hℓB x hx⟩
  refine ⟨⟨hB.2.1, ?_⟩, fun e => apex_not_mem hP (e ▸ apex_mem hB hP)⟩
  rw [← hlevel]
  exact ProjectiveFaces.Faces.isExtreme_level ℓ hlow

/-- An extreme point of a strictly convex body is exposed. -/
theorem exposed_of_extreme (hB : IsStrictBody B) {b : V} (hb : b ∈ B.extremePoints ℝ) :
    ∃ g : V →ₗ[ℝ] ℝ, (∀ y ∈ B, g b ≤ g y) ∧ ∀ y ∈ B, g y = g b → y = b := by
  obtain ⟨g, hgmin, y0, hy0, hgy0⟩ :=
    ProjectiveFaces.Faces.exists_support_of_not_mem_intrinsicInterior hB.2.1 hb.1
      (not_mem_intrinsicInterior_of_extreme hB.2.2.1 hb)
  refine ⟨g, hgmin, fun y hy hgy => ?_⟩
  set F := {x ∈ B | g x = g b} with hFdef
  have hFe : IsExtreme ℝ B F := ProjectiveFaces.Faces.isExtreme_level g hgmin
  have hFc : Convex ℝ F := ProjectiveFaces.Faces.convex_level hB.2.1 g (g b)
  have hFB : F ≠ B := fun e => by
    have : y0 ∈ F := e ▸ hy0
    exact absurd this.2 (ne_of_gt hgy0)
  have hsub : F ⊆ B.extremePoints ℝ := fun x hx =>
    hB.2.2.2 (ProjectiveFaces.Faces.face_subset_intrinsicFrontier hFe hFB hx)
  have := eq_singleton_of_subset_extremePoints hFc hsub (⟨hb.1, rfl⟩ : b ∈ F)
  have hyF : y ∈ F := ⟨hy, hgy⟩
  rw [this] at hyF
  exact hyF

/-- For an extreme point `b` of the base, the segment `[a, b]` is a proper face of the pyramid. -/
theorem segment_isFace (hB : IsStrictBody B) (hP : IsPyramid K B a) {b : V}
    (hb : b ∈ B.extremePoints ℝ) : IsFaceOf K (segment ℝ a b) ∧ segment ℝ a b ≠ K := by
  obtain ⟨ℓ, c, hℓB, hℓa⟩ := exists_height hB.nonempty hP.1
  obtain ⟨g, hgmin, hgexp⟩ := exposed_of_extreme hB hb
  set G : V →ₗ[ℝ] ℝ := g - (g a - g b) • ℓ with hG
  set c' : ℝ := g b - (g a - g b) * c with hc'
  have hGval : ∀ θ : ℝ, ∀ y ∈ B, G ((1 - θ) • a + θ • y) = c' + θ * (g y - g b) := by
    intro θ y hy
    have hℓ := height_param hℓB hℓa (θ := θ) hy
    simp only [hG, hc', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, map_add,
      map_smul]
    rw [hℓa, hℓB y hy]
    ring
  have hlow : ∀ x ∈ K, c' ≤ G x := by
    intro x hx
    obtain ⟨θ, hθ, y, hy, rfl⟩ := (mem_pyramid_iff hB hP).mp hx
    rw [hGval θ y hy]
    nlinarith [hgmin y hy, hθ.1]
  have hlevel : {x ∈ K | G x = c'} = segment ℝ a b := by
    ext x
    constructor
    · rintro ⟨hx, hxc⟩
      obtain ⟨θ, hθ, y, hy, rfl⟩ := (mem_pyramid_iff hB hP).mp hx
      rw [hGval θ y hy] at hxc
      have hprod : θ * (g y - g b) = 0 := by linarith
      rw [segment_eq_image]
      rcases mul_eq_zero.mp hprod with h0 | h0
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [h0]⟩
      · have : y = b := hgexp y hy (by linarith)
        subst this
        exact ⟨θ, hθ, rfl⟩
    · intro hx
      rw [segment_eq_image] at hx
      obtain ⟨θ, hθ, rfl⟩ := hx
      refine ⟨(mem_pyramid_iff hB hP).mpr ⟨θ, hθ, b, hb.1, rfl⟩, ?_⟩
      rw [hGval θ b hb.1]
      ring
  refine ⟨⟨convex_segment a b, ?_⟩, fun e => ?_⟩
  · rw [← hlevel]
    exact ProjectiveFaces.Faces.isExtreme_level G hlow
  · obtain ⟨y, hyB, hyb⟩ := exists_ne_of_one_le_finrank hB.2.2.1 hb.1
    have hyK := base_subset hB hP hyB
    rw [← e, segment_eq_image] at hyK
    obtain ⟨θ, hθ, hyθ⟩ := hyK
    have hu := param_unique hB hP hb.1 hyB (hyθ.trans (by simp : y = ((1 : ℝ) - 1) • a + (1 : ℝ) • y))
    rw [hu.1] at hyθ
    simp at hyθ
    exact hyb hyθ.symm

/-- **Maximal faces of a pyramid.** Every nonempty maximal proper face of the pyramid over a
strictly convex body is the base or a segment from the apex to an extreme point of the base. -/
theorem pyramid_lineFace (hB : IsStrictBody B) (hP : IsPyramid K B a) {L : Set V}
    (hL : IsLineFace K L) : L = B ∨ ∃ b ∈ B.extremePoints ℝ, L = segment ℝ a b := by
  have hLe := lf_isExtreme hL
  by_cases haL : a ∈ L
  · right
    -- `L` contains a point other than the apex
    have hex : ∃ x ∈ L, x ≠ a := by
      by_contra h
      push Not at h
      obtain ⟨e, he⟩ := (hB.1.extremePoints_nonempty hB.nonempty)
      have hsub : L ⊆ segment ℝ a e := fun x hx => h x hx ▸ left_mem_segment ℝ a e
      have hs := segment_isFace hB hP he
      rcases lf_max hL hs.1.1 hs.1.2 hsub with h1 | h1
      · have : e ∈ L := h1 ▸ right_mem_segment ℝ a e
        exact apex_not_mem hP (h e this ▸ he.1)
      · exact hs.2 h1
    -- the base point of every point of `L` other than the apex lies in `L ∩ B`
    have hbase : ∀ x ∈ L, x ≠ a → ∃ θ ∈ Icc (0 : ℝ) 1, ∃ y ∈ L ∩ B, x = (1 - θ) • a + θ • y := by
      intro x hx hxa
      obtain ⟨θ, hθ, y, hy, rfl⟩ := (mem_pyramid_iff hB hP).mp (lf_subset hL hx)
      have hθ0 : θ ≠ 0 := by rintro rfl; exact hxa (by simp)
      exact ⟨θ, hθ, y, ⟨base_mem_of_face hB hP hLe hθ hθ0 hy hx, hy⟩, rfl⟩
    obtain ⟨x0, hx0, hx0a⟩ := hex
    obtain ⟨-, -, b, hb, -⟩ := hbase x0 hx0 hx0a
    -- `L ∩ B` is a proper face of `B`, hence a single extreme point
    have hLBe : IsExtreme ℝ B (L ∩ B) :=
      (hLe.inter (base_isFace hB hP).1.2).mono (base_subset hB hP) inter_subset_right
    have hLBne : L ∩ B ≠ B := by
      intro e
      apply lf_ne hL
      apply le_antisymm (lf_subset hL)
      rw [hP.2]
      refine convexHull_min (insert_subset haL ?_) (lf_convex hL)
      exact e ▸ inter_subset_left
    have hLBc : Convex ℝ (L ∩ B) := (lf_convex hL).inter hB.2.1
    have hsubM : L ∩ B ⊆ B.extremePoints ℝ := fun x hx =>
      hB.2.2.2 (ProjectiveFaces.Faces.face_subset_intrinsicFrontier hLBe hLBne hx)
    have hLB : L ∩ B = {b} := eq_singleton_of_subset_extremePoints hLBc hsubM hb
    have hbext : b ∈ B.extremePoints ℝ := hsubM hb
    refine ⟨b, hbext, ?_⟩
    have hsub : L ⊆ segment ℝ a b := by
      intro x hx
      by_cases hxa : x = a
      · exact hxa ▸ left_mem_segment ℝ a b
      obtain ⟨θ, hθ, y, hy, rfl⟩ := hbase x hx hxa
      rw [hLB] at hy
      rw [mem_singleton_iff.mp hy, segment_eq_image]
      exact ⟨θ, hθ, rfl⟩
    have hs := segment_isFace hB hP hbext
    rcases lf_max hL hs.1.1 hs.1.2 hsub with h1 | h1
    · exact h1.symm
    · exact absurd h1 hs.2
  · left
    have hsub : L ⊆ B := by
      intro x hx
      obtain ⟨θ, hθ, y, hy, rfl⟩ := (mem_pyramid_iff hB hP).mp (lf_subset hL hx)
      rcases eq_or_lt_of_le hθ.2 with h1 | h1
      · subst h1
        simpa using hy
      · exfalso
        rcases eq_or_lt_of_le hθ.1 with h0 | h0
        · subst h0
          exact haL (by simpa using hx)
        · exact haL (hLe.left_mem_of_mem_openSegment (apex_mem hB hP) (base_subset hB hP hy) hx
            (mem_openSegment_param h0 h1 y))
    have hBf := base_isFace hB hP
    rcases lf_max hL hBf.1.1 hBf.1.2 hsub with h1 | h1
    · exact h1.symm
    · exact absurd h1 hBf.2

/-- The base meets the segment `[a, b]` only in `b`. -/
theorem base_inter_segment (hB : IsStrictBody B) (hP : IsPyramid K B a) {b : V} (hb : b ∈ B) :
    B ∩ segment ℝ a b = {b} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hb, right_mem_segment ℝ a b⟩, ?_⟩
  rintro x ⟨hxB, hxs⟩
  rw [segment_eq_image] at hxs
  obtain ⟨θ, hθ, rfl⟩ := hxs
  have hu := param_unique hB hP hb hxB
    ((by simp : (1 - θ) • a + θ • b = (1 - θ) • a + θ • b).trans
      (show (1 - θ) • a + θ • b = ((1 : ℝ) - 1) • a + (1 : ℝ) • ((1 - θ) • a + θ • b) by simp))
  rw [hu.1]
  simp

/-- Two segments from the apex to distinct points of the base meet only at the apex. -/
theorem segment_inter_segment (hB : IsStrictBody B) (hP : IsPyramid K B a) {b b' : V}
    (hb : b ∈ B) (hb' : b' ∈ B) (hbb' : b ≠ b') : segment ℝ a b ∩ segment ℝ a b' = {a} := by
  refine Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨left_mem_segment ℝ a b, left_mem_segment ℝ a b'⟩, ?_⟩
  rintro x ⟨hx, hx'⟩
  rw [segment_eq_image] at hx hx'
  obtain ⟨θ, hθ, rfl⟩ := hx
  obtain ⟨θ', hθ', e⟩ := hx'
  have hu := param_unique hB hP hb hb' e.symm
  by_cases hθ0 : θ = 0
  · subst hθ0
    simp
  · exact absurd (hu.2 hθ0) hbb'

/-- **Converse for pyramids.** The pyramid over a strictly convex body satisfies (a) and (b). -/
theorem conditions_of_pyramid (hB : IsStrictBody B) (hP : IsPyramid K B a) :
    MidpointsInFrontier K ∧ MaxFacesMeetInPoint K := by
  have hextK : K.extremePoints ℝ ⊆ insert a B := by
    rw [hP.2]
    exact extremePoints_convexHull_subset
  have hBf := base_isFace hB hP
  constructor
  · -- (a)
    have hseg_mid : ∀ q ∈ K.extremePoints ℝ, q ∈ B →
        midpoint ℝ a q ∈ intrinsicFrontier ℝ K := by
      intro q hq hqB
      have hqe : q ∈ B.extremePoints ℝ :=
        inter_extremePoints_subset_extremePoints_of_subset (base_subset hB hP) ⟨hqB, hq⟩
      have hs := segment_isFace hB hP hqe
      exact ProjectiveFaces.Faces.face_subset_intrinsicFrontier hs.1.2 hs.2
        (midpoint_mem_segment a q)
    intro p hp q hq hpq
    rcases hextK hp with rfl | hpB
    · rcases hextK hq with rfl | hqB
      · exact absurd rfl hpq
      · exact hseg_mid q hq hqB
    · rcases hextK hq with rfl | hqB
      · rw [midpoint_comm]
        exact hseg_mid p hp hpB
      · exact ProjectiveFaces.Faces.face_subset_intrinsicFrontier hBf.1.2 hBf.2
          (hB.2.1.midpoint_mem hpB hqB)
  · -- (b)
    intro L L' hL hL' hne
    rcases pyramid_lineFace hB hP hL with rfl | ⟨b, hb, rfl⟩ <;>
      rcases pyramid_lineFace hB hP hL' with rfl | ⟨b', hb', rfl⟩
    · exact absurd rfl hne
    · exact ⟨b', base_inter_segment hB hP hb'.1⟩
    · exact ⟨b, by rw [inter_comm]; exact base_inter_segment hB hP hb.1⟩
    · have hbb' : b ≠ b' := fun e => hne (e ▸ rfl)
      exact ⟨a, segment_inter_segment hB hP hb.1 hb'.1 hbb'⟩

end Pyramid

end ProjectiveFaces.Pyramid
