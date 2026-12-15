module

public import ProjectiveFaces.Projection.Defs
public import ProjectiveFaces.Regular.Defs

/-!
# Tangent spans at smooth points

For a supporting functional `f` of a convex set `L` at `p`, the lifted functional
`(s, v) ↦ f v - s f p` vanishes at height one exactly on the hyperplane `{f = f p}`. Its kernel in
the lifted span `E_L` is the tangent span `T_p(L)` of the paper: the linear span in `ℝ × V` of the
supporting hyperplane of `L` at `p` in the affine hull of `L` (`liftPt_mem_tangentSpan_iff`).

When `p` is smooth on `L` (`ProjectiveFaces.Regular.SmoothAt`: a unique supporting hyperplane),
this span has the property `IsTangentSpan` used in the projection theorem
(`isTangentSpan_tangentSpan`), and conversely every `T` with that property is the tangent span
(`isTangentSpan_iff`). A regular centre in the sense of `ProjectiveFaces.Regular.IsRegularCentre`
is therefore an `IsTangentCentre`.
-/

@[expose] public section

namespace ProjectiveFaces.Projection

open Set Module
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence (IsLineFace PlaneFaces)
open ProjectiveFaces.Regular (IsSupportAt SmoothAt)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The lift of the affine function `x ↦ f x - f p` to the linear functional
`(s, v) ↦ f v - s f p` on `ℝ × V`. -/
def liftForm (f : V →ₗ[ℝ] ℝ) (p : V) : ℝ × V →ₗ[ℝ] ℝ :=
  f ∘ₗ LinearMap.snd ℝ ℝ V - f p • LinearMap.fst ℝ ℝ V

omit [FiniteDimensional ℝ V] in
@[simp] theorem liftForm_apply (f : V →ₗ[ℝ] ℝ) (p : V) (z : ℝ × V) :
    liftForm f p z = f z.2 - z.1 * f p := by
  simp [liftForm, mul_comm]

/-- The tangent span `T_p(L)` defined by a supporting functional `f` of `L` at `p`: the kernel of
the lifted functional in the lifted span `E_L`. -/
def tangentSpan (L : Set V) (p : V) (f : V →ₗ[ℝ] ℝ) : Submodule ℝ (ℝ × V) :=
  spanLift L ⊓ LinearMap.ker (liftForm f p)

omit [FiniteDimensional ℝ V] in
/-- `(1, x)` lies in `E_L` exactly when `x` lies in the affine hull of `L`. -/
theorem liftPt_mem_spanLift_iff {L : Set V} {x : V} :
    liftPt x ∈ spanLift L ↔ x ∈ affineSpan ℝ L := by
  refine ⟨mem_affineSpan_of_liftPt_mem_span, fun hx => ?_⟩
  rcases L.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp [AffineSubspace.notMem_bot] at hx
  rw [spanLift, span_liftPt_eq_sup hx₀]
  have hd : x - x₀ ∈ vectorSpan ℝ L := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hx (subset_affineSpan ℝ L hx₀)
  have : liftPt x = liftPt x₀ + LinearMap.inr ℝ ℝ V (x - x₀) := by
    ext <;> simp [liftPt]
  rw [this]
  exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) ⟨_, hd, rfl⟩

omit [FiniteDimensional ℝ V] in
/-- The points of height one of the tangent span are the lifts of the supporting hyperplane
`{x ∈ aff L | f x = f p}`. -/
theorem liftPt_mem_tangentSpan_iff {L : Set V} {p : V} {f : V →ₗ[ℝ] ℝ} {x : V} :
    liftPt x ∈ tangentSpan L p f ↔ x ∈ affineSpan ℝ L ∧ f x = f p := by
  simp [tangentSpan, liftPt_mem_spanLift_iff, sub_eq_zero]

/-- The dimension of the tangent span is one less than that of `E_L`. -/
theorem finrank_tangentSpan {L : Set V} {p : V} {f : V →ₗ[ℝ] ℝ} (hf : IsSupportAt L p f) :
    finrank ℝ (tangentSpan L p f) + 1 = finrank ℝ (spanLift L) := by
  set F := liftForm f p
  obtain ⟨y, hyL, hy⟩ := hf.2
  have hFy : F (liftPt y) ≠ 0 := by simp [F]; linarith
  have hyE : liftPt y ∈ spanLift L := Submodule.subset_span (mem_image_of_mem _ hyL)
  have hrange : finrank ℝ (LinearMap.range F) = 1 := by
    have hle : finrank ℝ (LinearMap.range F) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range F)
    have hpos : 0 < finrank ℝ (LinearMap.range F) := by
      rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
      intro h0
      exact hFy (by simpa [h0] using LinearMap.mem_range_self F (liftPt y))
    omega
  have hker := LinearMap.finrank_range_add_finrank_ker F
  rw [hrange] at hker
  have hlt : LinearMap.ker F < spanLift L ⊔ LinearMap.ker F := by
    refine lt_of_le_of_ne le_sup_right fun e => hFy ?_
    have : liftPt y ∈ LinearMap.ker F := e ▸ Submodule.mem_sup_left hyE
    exact this
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := Submodule.finrank_le (spanLift L ⊔ LinearMap.ker F)
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (spanLift L) (LinearMap.ker F)
  show finrank ℝ (spanLift L ⊓ LinearMap.ker F : Submodule ℝ (ℝ × V)) + 1 = _
  omega

/-- **The tangent span at a smooth point.** If `p` is smooth on the convex set `L` and `f` is a
supporting functional at `p`, the tangent span is a hyperplane of `E_L` through `(1, p)`, killed by
every linear functional that is nonnegative on the lift of `L` and vanishes at `(1, p)`. -/
theorem isTangentSpan_tangentSpan {L : Set V} {p : V} (hs : SmoothAt L p) {f : V →ₗ[ℝ] ℝ}
    (hf : IsSupportAt L p f) : IsTangentSpan L p (tangentSpan L p f) := by
  refine ⟨⟨Submodule.subset_span (mem_image_of_mem _ hs.1), by simp⟩, inf_le_left,
    finrank_tangentSpan hf, fun g hg hgp t ht => ?_⟩
  set φ := g ∘ₗ LinearMap.inr ℝ ℝ V
  have hgx : ∀ x, g (liftPt x) = φ x - φ p := by
    intro x
    have h1 : liftPt x = liftPt p + LinearMap.inr ℝ ℝ V (x - p) := by ext <;> simp [liftPt]
    rw [h1, map_add, hgp, zero_add]
    simp only [φ, LinearMap.comp_apply, map_sub]
  have hφ : ∀ y ∈ L, φ p ≤ φ y := fun y hy => by have := hg y hy; rw [hgx] at this; linarith
  obtain ⟨c, -, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ y ∈ L, φ y - φ p = c * (f y - f p) := by
    by_cases hnc : ∃ y ∈ L, φ p < φ y
    · obtain ⟨c, hc, hcy⟩ := hs.2.2 f φ hf ⟨hφ, hnc⟩
      exact ⟨c, hc.le, hcy⟩
    · push Not at hnc
      exact ⟨0, le_rfl, fun y hy => by
        rw [le_antisymm (hnc y hy) (hφ y hy)]; simp⟩
  have heq : Set.EqOn (⇑g) (⇑(c • liftForm f p)) (liftPt '' L) := by
    rintro _ ⟨y, hy, rfl⟩
    simp [hgx, hc y hy]
  have := LinearMap.eqOn_span heq ht.1
  rw [this, LinearMap.smul_apply, LinearMap.mem_ker.1 ht.2, smul_zero]

/-- Conversely, any `T` with the property `IsTangentSpan L p T` is the tangent span defined by any
supporting functional at `p`. So `IsTangentSpan` determines `T_p(L)`. -/
theorem isTangentSpan_iff {L : Set V} {p : V} (hs : SmoothAt L p) {f : V →ₗ[ℝ] ℝ}
    (hf : IsSupportAt L p f) {T : Submodule ℝ (ℝ × V)} :
    IsTangentSpan L p T ↔ T = tangentSpan L p f := by
  refine ⟨fun hT => ?_, fun e => e ▸ isTangentSpan_tangentSpan hs hf⟩
  have hle : T ≤ tangentSpan L p f := by
    intro t ht
    refine ⟨hT.2.1 ht, LinearMap.mem_ker.2 ?_⟩
    refine hT.2.2.2 (liftForm f p) (fun x hx => ?_) (by simp) t ht
    simpa using hf.1 x hx
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  have := finrank_tangentSpan hf
  have := hT.2.2.1
  omega

/-- A regular centre (`ProjectiveFaces.Regular.IsRegularCentre`) is smooth on two distinct line
faces with tangent spans. -/
theorem isTangentCentre_of_regular {K : Set V} {p : V}
    (hreg : ProjectiveFaces.Regular.IsRegularCentre K p) : IsTangentCentre K p := by
  obtain ⟨-, L, L', hL, hL', hne, hs, hs'⟩ := hreg
  obtain ⟨f, hf⟩ := hs.2.1
  obtain ⟨f', hf'⟩ := hs'.2.1
  exact ⟨L, L', _, _, hL, hL', hne, hs.1, hs'.1, isTangentSpan_tangentSpan hs hf,
    isTangentSpan_tangentSpan hs' hf'⟩

end ProjectiveFaces.Projection
