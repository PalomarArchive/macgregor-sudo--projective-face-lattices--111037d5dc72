module

public import ProjectiveFaces.Charts.Side

/-!
# Reading a point off `L₁₂` through the deletion maps

For an extreme point `p` off the side `L₁₂ = side K e 2`, normalized by `a₃ = 1`, the deletion map
`P₂` (from `e 1` onto `L₁₃`) sends it to the normalized representative of the point where the
line face through `e 1` and `p` meets `L₁₃` (`reading_one`); symmetrically `P₁` (from `e 0` onto
`L₂₃`) reads the point on `L₂₃` (`reading_zero`). This is the remark after Lemma 4.1 in the paper:
"the projections `P₁, P₂` keep `a₃`, so in the chart `a₃ = 1` they need no rescaling."

The file also transports the side chart of `ProjectiveFaces.Charts.sideChartX` to the other sides
by reordering the triangle (`sideChart_gen`).
-/

@[expose] public section

namespace ProjectiveFaces.Charts

open Set Module
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence (IsFaceOf IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines
open ProjectiveFaces.Projection
open ProjectiveFaces.Triangle

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

section Plane

variable (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
  {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h)
include hK hcv hP hh

/-- **The side chart on any side.** For a reordering `σ` of the triangle with
`σ 0 = k`, `σ 1 = j`, `σ 2 = m`: the extreme points of `side K e j` other than `e k`, normalized
by `a_m = 1`, are the vectors `q(x) (1, e k) + (1, e m) + x`, one for each `x` in the side space. -/
theorem sideChart_gen {e : Fin 3 → V} (hT : IsTriangle K e) (σ : Equiv.Perm (Fin 3))
    {j k m : Fin 3} (h0 : σ 0 = k) (h1 : σ 1 = j) (h2 : σ 2 = m) :
    ∃ q : sideSpace K h e j → ℝ, q 0 = 0 ∧ (∀ x, x ≠ 0 → 0 < q x) ∧
      (∀ x, ∃! τ, τ ∈ side K e j ∩ K.extremePoints ℝ ∧ τ ≠ e k ∧
        ∃ t : ℝ, 0 < t ∧ t • liftPt τ = q x • liftPt (e k) + liftPt (e m) + (x : ℝ × V)) ∧
      (∀ τ ∈ side K e j ∩ K.extremePoints ℝ, τ ≠ e k →
        ∃! x : sideSpace K h e j, ∃ t : ℝ, 0 < t ∧
          t • liftPt τ = q x • liftPt (e k) + liftPt (e m) + (x : ℝ × V)) := by
  subst h0 h1 h2
  have H := sideChartX hK hcv hP hh (isTriangle_comp_perm hT σ)
  rw [sideSpace_perm hK hcv hP hT, side_perm hK hcv hP hT] at H
  exact H

variable {e : Fin 3 → V} (hT : IsTriangle K e)
include hT

/-- **Reading through `P₂`.** -/
theorem reading_one {p σ : V} (hp : p ∈ K.extremePoints ℝ) (hp2 : p ∉ side K e 2)
    (hσ : σ ∈ side K e 1 ∩ K.extremePoints ℝ) (hpj : p ∈ (join K (e 1) σ : Set V)) {c t : ℝ}
    (ht : 0 < t) {x : ℝ × V} (hx : x ∈ sideSpace K h e 1)
    (heq : t • liftPt σ = c • liftPt (e 0) + liftPt (e 2) + x) :
    deletion K h e 1 ((vcoord K h e 2 (liftPt p))⁻¹ • liftPt p) =
      c • liftPt (e 0) + liftPt (e 2) + x := by
  have hspec := (ProjectiveFaces.AllCentres.allCentreProjection_spec hK hcv hP hh (hT.1 1)
    (side_isLineFace hK hcv hP hT 1) (vertex_not_mem_side hK hcv hP hT 1)).2.2.2.2.2.2
  obtain ⟨s, -, hs⟩ := (hspec σ hσ (liftPt p) (liftPt_mem_liftCone hp.1)).2
    (liftPt_mem_liftCone hpj)
  change deletion K h e 1 (liftPt p) = s • liftPt σ at hs
  have hpos := vcoord_pos hK hcv hP hh hT 2 hp hp2
  set a := vcoord K h e 2 (liftPt p) with ha
  set r : ℝ × V := a⁻¹ • liftPt p with hr
  have hrK : r ∈ spanLift K := Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp.1, rfl⟩)
  have hw : deletion K h e 1 r = (a⁻¹ * s * t⁻¹) • (c • liftPt (e 0) + liftPt (e 2) + x) := by
    rw [hr, map_smul, hs, ← heq, smul_smul, smul_smul]
    congr 1
    field_simp
  have z0 := zero_mem (sideSpace K h e 0)
  have z2 := zero_mem (sideSpace K h e 2)
  have ha2w : vcoord K h e 2 (deletion K h e 1 r) = 1 := by
    rw [eq_cvec hK hcv hP hh hT hrK, deletion_cvec_one hK hcv hP hh hT
      (sideCoord_mem' hK hcv hP hh hT 0 hrK) (sideCoord_mem' hK hcv hP hh hT 1 hrK)
      (sideCoord_mem' hK hcv hP hh hT 2 hrK), vcoord_cvec hK hcv hP hh hT z0
      (sideCoord_mem' hK hcv hP hh hT 1 hrK) z2]
    simp [hr, ← ha, inv_mul_cancel₀ hpos.ne']
  have ha2rhs : vcoord K h e 2 (c • liftPt (e 0) + liftPt (e 2) + x) = 1 := by
    rw [sx_eq, vcoord_cvec hK hcv hP hh hT z0 hx z2]
    simp
  rw [hw, map_smul, ha2rhs, smul_eq_mul, mul_one] at ha2w
  rw [hw, ha2w, one_smul]

/-- **Reading through `P₁`.** -/
theorem reading_zero {p τ : V} (hp : p ∈ K.extremePoints ℝ) (hp2 : p ∉ side K e 2)
    (hτ : τ ∈ side K e 0 ∩ K.extremePoints ℝ) (hpj : p ∈ (join K (e 0) τ : Set V)) {c t : ℝ}
    (ht : 0 < t) {y : ℝ × V} (hy : y ∈ sideSpace K h e 0)
    (heq : t • liftPt τ = c • liftPt (e 1) + liftPt (e 2) + y) :
    deletion K h e 0 ((vcoord K h e 2 (liftPt p))⁻¹ • liftPt p) =
      c • liftPt (e 1) + liftPt (e 2) + y := by
  have hs0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
  have hs1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
  have hs2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have hT' := isTriangle_comp_perm hT (Equiv.swap 0 1)
  have H := @reading_one V _ _ _ K hK hcv hP h hh _ hT' p τ hp
  rw [side_perm hK hcv hP hT, side_perm hK hcv hP hT, sideSpace_perm hK hcv hP hT,
    deletion_perm hK hcv hP hT, vcoord_perm hK hcv hP hT] at H
  simp only [Function.comp_apply, hs0, hs1, hs2] at H
  exact H hp2 hτ hpj ht hy heq

end Plane

end ProjectiveFaces.Charts
