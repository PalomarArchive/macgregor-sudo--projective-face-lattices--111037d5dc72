module

public import ProjectiveFaces.AllCentres
public import ProjectiveFaces.Hull.Exact

/-!
# The extreme rays of a line face form an ovoid

Let `K` be a compact convex set in a finite-dimensional real normed space whose faces form a
projective plane, lifted to height one in `ℝ × V`. For a line face `L` the projectivized extreme
rays `ℝ (1, q)`, `q ∈ L ∩ ext K`, lie in the projective space of the lifted span `E_L`. This file
proves the two ovoid conditions of Proposition 3.6 of the paper:

* no three distinct extreme points of `K` have linearly dependent lifts (`liftPt_not_mem_span_pair`);
* at an extreme point `p` of `L`, a projective line `ℝ (1, p) + ℝ v` of `ℙ(E_L)` meets the ovoid only
  at `p` exactly when `v` lies in the tangent span `T_p(L)` (`mem_tangentSpan_iff_secant`).

The affine form of the second statement is `tangent_affine`: for a direction `u` of the affine hull
of `L` and a supporting functional `f` at `p`, `f u = 0` exactly when the affine line `p + ℝ u`
contains no extreme point of `K` on `L` other than `p`. Both halves follow the paper: strict
convexity of `L` for one, and for the other the uniqueness of the supporting hyperplane at `p`
(Proposition 3.5, `ProjectiveFaces.AllCentres.smoothOnAllLines`), applied to a supporting functional
of the convex set `L + ℝ u` at `p`.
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
/-- An extreme point of `K` written as a strict convex combination of two points of `K` equals
both of them. -/
theorem eq_of_extreme_combo {x y z : V} (hx : x ∈ K.extremePoints ℝ) (hy : y ∈ K) (hz : z ∈ K)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (h : a • y + b • z = x) :
    y = x ∧ z = x :=
  (mem_extremePoints.1 hx).2 y hy z hz ⟨a, b, ha, hb, hab, h⟩

omit [FiniteDimensional ℝ V] in
/-- **No three extreme points are collinear.** For distinct extreme points `p`, `q`, `r` of `K`,
the lift `(1, r)` is not in the span of `(1, p)` and `(1, q)`. -/
theorem liftPt_not_mem_span_pair {p q r : V} (hp : p ∈ K.extremePoints ℝ)
    (hq : q ∈ K.extremePoints ℝ) (hr : r ∈ K.extremePoints ℝ) (_hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) : liftPt r ∉ Submodule.span ℝ {liftPt p, liftPt q} := by
  intro hmem
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hmem
  have h1 : a + b = 1 := by simpa [liftPt] using congrArg Prod.fst hab
  have h2 : a • p + b • q = r := by simpa [liftPt] using congrArg Prod.snd hab
  have hpK := hp.1
  have hqK := hq.1
  have hrK := hr.1
  rcases lt_or_ge 0 a with ha | ha
  · rcases lt_or_ge 0 b with hb | hb
    · exact hpr (eq_of_extreme_combo hr hpK hqK ha hb h1 h2).1
    · -- `p` lies strictly between `r` and `q`
      rcases hb.lt_or_eq with hb | hb
      · have ha' : 0 < a := ha
        have e : a⁻¹ • r + (-b / a) • q = p := by
          rw [← h2]
          have : a ≠ 0 := ha'.ne'
          (match_scalars <;> field_simp) <;> ring
        have hs : a⁻¹ + -b / a = 1 := by
          field_simp
          linarith
        exact hpr (eq_of_extreme_combo hp hrK hqK (inv_pos.2 ha')
          (div_pos (neg_pos.2 hb) ha') hs e).1.symm
      · subst hb
        have : a = 1 := by linarith
        subst this
        simp at h2
        exact hpr h2
  · rcases ha.lt_or_eq with ha | ha
    · -- `q` lies strictly between `r` and `p`
      have hb' : 0 < b := by linarith
      have e : b⁻¹ • r + (-a / b) • p = q := by
        rw [← h2]
        have : b ≠ 0 := hb'.ne'
        (match_scalars <;> field_simp) <;> ring
      have hs : b⁻¹ + -a / b = 1 := by
        field_simp
        linarith
      exact hqr (eq_of_extreme_combo hq hrK hpK (inv_pos.2 hb') (div_pos (neg_pos.2 ha) hb')
        hs e).1.symm
    · subst ha
      have : b = 1 := by linarith
      subst this
      simp at h2
      exact hqr h2

omit [FiniteDimensional ℝ V] in
/-- A lift `(1, q)` lies on the projective line through `(1, p)` and `v` exactly when `q` lies on
the affine line through `p` in the direction `v.2 - v.1 • p`. -/
theorem liftPt_mem_span_pair_iff {p q : V} {v : ℝ × V} :
    liftPt q ∈ Submodule.span ℝ {liftPt p, v} ↔ ∃ b : ℝ, q = p + b • (v.2 - v.1 • p) := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, hab⟩
    have h1 : a + b * v.1 = 1 := by simpa [liftPt] using congrArg Prod.fst hab
    have h2 : a • p + b • v.2 = q := by simpa [liftPt] using congrArg Prod.snd hab
    refine ⟨b, ?_⟩
    rw [← h2]
    have : a = 1 - b * v.1 := by linarith
    subst this
    module
  · rintro ⟨b, rfl⟩
    refine ⟨1 - b * v.1, b, Prod.ext ?_ ?_⟩
    · simp [liftPt]
    · simp only [liftPt, Prod.snd_add, Prod.smul_snd]
      module

omit [FiniteDimensional ℝ V] in
/-- For `v ∈ E_L` and `p ∈ L`, the vector `v.2 - v.1 • p` is a direction of the affine hull
of `L`. -/
theorem sub_mem_vectorSpan_of_mem_spanLift {L : Set V} {p : V} (hp : p ∈ L) {v : ℝ × V}
    (hv : v ∈ spanLift L) : v.2 - v.1 • p ∈ vectorSpan ℝ L := by
  rw [spanLift, span_liftPt_eq_sup hp, Submodule.mem_sup] at hv
  obtain ⟨a, ha, b, hb, rfl⟩ := hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hb
  convert hw using 1
  simp [liftPt]

omit [FiniteDimensional ℝ V] in
/-- The lifted functional of `f` at `p` evaluated at `v`. -/
theorem liftForm_eq (f : V →ₗ[ℝ] ℝ) (p : V) (v : ℝ × V) :
    liftForm f p v = f (v.2 - v.1 • p) := by
  simp [liftForm_apply, map_sub, map_smul]

omit [FiniteDimensional ℝ V] in
/-- A linear functional vanishing on all differences `y - p`, `y ∈ L`, with `p ∈ L`, vanishes on
the direction space of the affine hull of `L`. -/
theorem eq_zero_on_vectorSpan {L : Set V} {p : V} (hp : p ∈ L) (φ : V →ₗ[ℝ] ℝ)
    (hφ : ∀ y ∈ L, φ (y - p) = 0) {u : V} (hu : u ∈ vectorSpan ℝ L) : φ u = 0 := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ hp] at hu
  have hle : Submodule.span ℝ ((· -ᵥ p) '' L) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact hφ y hy
  exact hle hu

section Plane

variable (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
include hK hcv hP

/-- A point of a line face that is not in its relative interior is an extreme point of `K`. -/
theorem mem_extremePoints_of_not_mem_intrinsicInterior {L : Set V} (hL : IsLineFace K L) {m : V}
    (hm : m ∈ L) (hmi : m ∉ intrinsicInterior ℝ L) : m ∈ L ∩ K.extremePoints ℝ := by
  rw [← (ProjectiveFaces.PlaneTopology.lineFace_frontier hK hcv hP hL).1,
    ← intrinsicClosure_sdiff_intrinsicInterior]
  exact ⟨subset_intrinsicClosure hm, hmi⟩

/-- Along a direction from a point `p` of a line face, if `p + w` lies on the face then the far
end of the chord from `p` through `p + w` is an extreme point of `K` of the form `p + s • w` with
`s ≥ 1`. -/
theorem exists_far_end {L : Set V} (hL : IsLineFace K L) {p w : V} (hp : p ∈ L)
    (hw : p + w ∈ L) (hw0 : w ≠ 0) :
    ∃ s : ℝ, 1 ≤ s ∧ p + s • w ∈ L ∩ K.extremePoints ℝ := by
  have hLc := lf_isCompact hL hK
  have hemb : Topology.IsClosedEmbedding fun t : ℝ => p + t • w :=
    (Homeomorph.addLeft p).isClosedEmbedding.comp (isClosedEmbedding_smul_left hw0)
  set T : Set ℝ := Ici 0 ∩ (fun t : ℝ => p + t • w) ⁻¹' L with hT
  have hTc : IsCompact T := (hemb.isCompact_preimage hLc).inter_left isClosed_Ici
  have h1T : (1 : ℝ) ∈ T := ⟨mem_Ici.2 zero_le_one, by simpa using hw⟩
  obtain ⟨s, ⟨hs0, hsL⟩, hsmax⟩ := hTc.exists_isGreatest ⟨1, h1T⟩
  have hs1 : 1 ≤ s := hsmax h1T
  refine ⟨s, hs1, ?_⟩
  refine mem_extremePoints_of_not_mem_intrinsicInterior hK hcv hP hL hsL ?_
  intro hint
  obtain ⟨ε, hε, hεL⟩ := ProjectiveFaces.Faces.extend_past_intrinsicInterior hint
    (subset_affineSpan ℝ L hp)
  have hmem : s * (1 + ε) ∈ T := by
    refine ⟨mem_Ici.2 (by positivity), ?_⟩
    show p + (s * (1 + ε)) • w ∈ L
    convert hεL using 1
    module
  have := hsmax hmem
  nlinarith

/-- **Tangent directions, affine form.** Let `p` be an extreme point of `K` on the line face `L`,
`f` a supporting functional of `L` at `p`, and `u` a direction of the affine hull of `L`. Then
`f u = 0` exactly when the affine line `p + ℝ u` contains no extreme point of `K` on `L` other
than `p`. -/
theorem tangent_affine {L : Set V} (hL : IsLineFace K L) {p : V}
    (hp : p ∈ L ∩ K.extremePoints ℝ) {f : V →ₗ[ℝ] ℝ} (hf : IsSupportAt L p f) {u : V}
    (hu : u ∈ vectorSpan ℝ L) :
    f u = 0 ↔ ∀ q ∈ L ∩ K.extremePoints ℝ, (∃ b : ℝ, q = p + b • u) → q = p := by
  have hLcv := lf_convex hL
  have hLK := lf_subset hL
  constructor
  · -- strict convexity: a second point on the supporting hyperplane would put its midpoint with
    -- `p` on the relative boundary
    rintro hfu q hq ⟨b, rfl⟩
    by_contra hne
    set m : V := p + (b / 2) • u with hm
    have hmc : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • (p + b • u) = m := by rw [hm]; module
    have hmL : m ∈ L := by
      rw [← hmc]
      exact hLcv hp.1 hq.1 (by norm_num) (by norm_num) (by norm_num)
    have hfm : f m = f p := by simp [hm, hfu]
    have hsupp : IsSupportAt L m f := by
      refine ⟨fun y hy => hfm ▸ hf.1 y hy, ?_⟩
      obtain ⟨y, hy, hlt⟩ := hf.2
      exact ⟨y, hy, hfm ▸ hlt⟩
    have hmM := mem_extremePoints_of_not_mem_intrinsicInterior hK hcv hP hL hmL
      (ProjectiveFaces.Regular.not_mem_intrinsicInterior_of_support hsupp)
    have := eq_of_extreme_combo hmM.2 (hLK hp.1) (hLK hq.1) (by norm_num) (by norm_num)
      (by norm_num) hmc
    exact hne (this.2.trans this.1.symm)
  · intro H
    -- Step A: the affine line meets `L` only at `p`
    have hA : ∀ y ∈ L, ∀ t : ℝ, y = p + t • u → y = p := by
      intro y hy t hyt
      by_contra hne
      have hw0 : y - p ≠ 0 := sub_ne_zero.2 hne
      obtain ⟨s, hs1, hsM⟩ := exists_far_end hK hcv hP hL hp.1 (by simpa using hy) hw0
      have hq := H _ hsM ⟨s * t, by rw [hyt]; module⟩
      have : s • (y - p) = 0 := by
        have := congrArg (· - p) hq
        simpa using this
      rcases smul_eq_zero.1 this with h | h
      · linarith
      · exact hw0 h
    -- Step B: `p` is not in the relative interior of `S = L + ℝ u`
    set S : Set V := {z | ∃ y ∈ L, ∃ t : ℝ, z = y + t • u} with hS
    have hScv : Convex ℝ S := by
      rintro z₁ ⟨y₁, hy₁, t₁, rfl⟩ z₂ ⟨y₂, hy₂, t₂, rfl⟩ a b ha hb hab
      refine ⟨a • y₁ + b • y₂, hLcv hy₁ hy₂ ha hb hab, a * t₁ + b * t₂, ?_⟩
      module
    have hLS : L ⊆ S := fun y hy => ⟨y, hy, 0, by simp⟩
    obtain ⟨c, hcL, hcp⟩ : ∃ c ∈ L, c ≠ p := by
      obtain ⟨a, ha, b, hb, hab⟩ := hP.lineAxioms.exists_two_of_isLineFace hK hcv hL
      by_cases hap : a = p
      · exact ⟨b, hb.1, fun h => hab (hap.trans h.symm)⟩
      · exact ⟨a, ha.1, hap⟩
    have hpS : p ∉ intrinsicInterior ℝ S := by
      intro hint
      obtain ⟨ε, hε, y, hy, t, hyt⟩ := ProjectiveFaces.Faces.extend_past_intrinsicInterior hint
        (subset_affineSpan ℝ S (hLS hcL))
      have hε1 : 0 < 1 + ε := by linarith
      set z : V := (1 / (1 + ε)) • y + (ε / (1 + ε)) • c with hz
      have hsum : 1 / (1 + ε) + ε / (1 + ε) = 1 := by
        rw [← add_div, div_self hε1.ne']
      have hzL : z ∈ L := hLcv hy hcL (by positivity) (by positivity) hsum
      have hzline : z = p + (-(t / (1 + ε))) • u := by
        rw [hz]
        have e : y = p + ε • (p - c) - t • u := by rw [hyt]; abel
        rw [e]
        (match_scalars <;> field_simp) <;> ring
      have hzp := hA z hzL _ hzline
      have := eq_of_extreme_combo hp.2 (hLK hy) (hLK hcL) (by positivity) (by positivity)
        hsum (hz ▸ hzp)
      exact hcp this.2
    -- Step C: a supporting functional of `S` at `p` vanishes on `u` and supports `L` at `p`
    obtain ⟨g, hgmin, z₀, hz₀S, hz₀⟩ :=
      ProjectiveFaces.Faces.exists_support_of_not_mem_intrinsicInterior hScv (hLS hp.1) hpS
    have hgu : g u = 0 := by
      have h1 := hgmin (p + (1 : ℝ) • u) ⟨p, hp.1, 1, rfl⟩
      have h2 := hgmin (p + (-1 : ℝ) • u) ⟨p, hp.1, -1, rfl⟩
      simp only [map_add, map_smul, smul_eq_mul] at h1 h2
      linarith
    have hg : IsSupportAt L p g := by
      refine ⟨fun y hy => hgmin y (hLS hy), ?_⟩
      obtain ⟨y, hy, t, rfl⟩ := hz₀S
      refine ⟨y, hy, ?_⟩
      simpa [map_add, map_smul, hgu] using hz₀
    -- Step D: uniqueness of the supporting hyperplane (Proposition 3.5)
    have hsm : SmoothAt L p := ProjectiveFaces.AllCentres.smoothOnAllLines hK hcv hP hL hp
    obtain ⟨c', hc', hgf⟩ := hsm.2.2 f g hf hg
    have hφ := eq_zero_on_vectorSpan hp.1 (g - c' • f) (fun y hy => by
      have := hgf y hy
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, smul_eq_mul]
      linarith) hu
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hgu, zero_sub,
      neg_eq_zero, mul_eq_zero] at hφ
    exact hφ.resolve_left hc'.ne'

/-- **The tangent hyperplane of the ovoid.** For an extreme point `p` of `K` on the line face `L`
and a supporting functional `f` of `L` at `p`, a vector `v` of `E_L` lies in the tangent span
`T_p(L)` exactly when the projective line `ℝ (1, p) + ℝ v` contains no lift of an extreme point
of `K` on `L` other than `p`. -/
theorem mem_tangentSpan_iff_secant {L : Set V} (hL : IsLineFace K L) {p : V}
    (hp : p ∈ L ∩ K.extremePoints ℝ) {f : V →ₗ[ℝ] ℝ} (hf : IsSupportAt L p f) {v : ℝ × V}
    (hv : v ∈ spanLift L) :
    v ∈ tangentSpan L p f ↔
      ∀ q ∈ L ∩ K.extremePoints ℝ, liftPt q ∈ Submodule.span ℝ {liftPt p, v} → q = p := by
  have hu := sub_mem_vectorSpan_of_mem_spanLift hp.1 hv
  have key := tangent_affine hK hcv hP hL hp hf hu
  simp only [tangentSpan, Submodule.mem_inf, LinearMap.mem_ker, liftForm_eq,
    liftPt_mem_span_pair_iff]
  exact ⟨fun h => key.1 h.2, fun h => ⟨hv, key.2 h⟩⟩

end Plane

end ProjectiveFaces.Cap
