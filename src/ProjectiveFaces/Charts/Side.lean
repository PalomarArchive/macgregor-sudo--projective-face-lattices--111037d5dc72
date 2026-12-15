module

public import ProjectiveFaces.Charts.Basic

/-!
# The chart of one side (Proposition 4.2(i))

For a triangle `e` (the paper's `e₁, e₂, e₃` are `e 0, e 1, e 2`), the side `L₁₃ = side K e 1`
through `e 0` and `e 2` and its side space `X = sideSpace K h e 1`: the extreme points `σ` of `K`
on `L₁₃` other than `e 0`, normalized by `a₃ = 1`, are exactly the vectors
`s_x = q_X(x) (1, e 0) + (1, e 2) + x`, one for each `x ∈ X`, with `q_X(0) = 0` and `q_X > 0`
elsewhere (`sideChartX`). The proof is the paper's: the hyperplane `E_{L₁₃} ∩ ker a₃` is the
tangent hyperplane of the ovoid at `e 0`, so the projective line through `(1, e 0)` and
`(1, e 2) + x` meets the ovoid in exactly one further point (`ProjectiveFaces.Cap.uniqueSecantAtPole`).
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

omit [FiniteDimensional ℝ V] in
theorem sx_eq (e : Fin 3 → V) (c : ℝ) (x : ℝ × V) :
    c • liftPt (e 0) + liftPt (e 2) + x = cvec e c 0 1 0 x 0 := by
  simp [cvec]

section Plane

variable (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
  {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h) {e : Fin 3 → V}
  (hT : IsTriangle K e)
include hK hcv hP hh hT

omit hh in
theorem e0_mem_side1 : e 0 ∈ side K e 1 := mem_side_of_ne hK hcv hP hT (i := 0) (k := 1) (by decide)
omit hh in
theorem e2_mem_side1 : e 2 ∈ side K e 1 := mem_side_of_ne hK hcv hP hT (i := 2) (k := 1) (by decide)

/-- A point of `L₁₃` other than `e 0` is off `L₁₂`, so has positive `a₃`. -/
theorem vcoord_two_pos_of_side1 {σ : V} (hσ : σ ∈ side K e 1 ∩ K.extremePoints ℝ)
    (hσ0 : σ ≠ e 0) : 0 < vcoord K h e 2 (liftPt σ) :=
  vcoord_pos hK hcv hP hh hT 2 hσ.2 fun h2 =>
    hσ0 (eq_vertex_of_mem_sides hK hcv hP hT (j := 1) (k := 2) (m := 0) (by decide) (by decide)
      (by decide) hσ.2 hσ.1 h2)

/-- The secant through `(1, e 0)` and `(1, e 2) + x` meets the ovoid in exactly one further
point. -/
theorem secant_unique {x : ℝ × V} (hx : x ∈ sideSpace K h e 1) :
    ∃! σ, σ ∈ side K e 1 ∩ K.extremePoints ℝ ∧ σ ≠ e 0 ∧
      liftPt σ ∈ Submodule.span ℝ {liftPt (e 0), liftPt (e 2) + x} := by
  have hL := side_isLineFace hK hcv hP hT 1
  have hTan := isTangentSpan_side hK hcv hP hh hT (j := 1) (k := 0) (m := 2) (by decide)
    (by decide) (by decide)
  have hv : liftPt (e 2) + x ∈ spanLift (side K e 1) :=
    add_mem (Submodule.subset_span ⟨e 2, e2_mem_side1 hK hcv hP hT, rfl⟩)
      (mem_sideSpace_iff.1 hx).1
  refine ProjectiveFaces.Cap.uniqueSecantAtPole hK hcv hP hL
    ⟨e0_mem_side1 hK hcv hP hT, hT.1 0⟩ hTan hv ?_
  intro hmem
  have h2 := (Submodule.mem_inf.1 hmem).2
  rw [LinearMap.mem_ker, map_add, vcoord_self hK hcv hP hh hT,
    vcoord_sideSpace hK hcv hP hh hT 2 1 hx] at h2
  norm_num at h2

/-- Membership in the secant, in normalized form. -/
theorem secant_iff {x : ℝ × V} (hx : x ∈ sideSpace K h e 1) {σ : V}
    (hσ : σ ∈ side K e 1 ∩ K.extremePoints ℝ) (hσ0 : σ ≠ e 0) :
    liftPt σ ∈ Submodule.span ℝ {liftPt (e 0), liftPt (e 2) + x} ↔
      ∃ c t : ℝ, 0 < t ∧ t • liftPt σ = c • liftPt (e 0) + liftPt (e 2) + x := by
  constructor
  · intro hmem
    obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.1 hmem
    have hpos := vcoord_two_pos_of_side1 hK hcv hP hh hT hσ hσ0
    have hβ : β = vcoord K h e 2 (liftPt σ) := by
      rw [← hαβ, map_add, map_smul, map_smul, map_add, vcoord_self hK hcv hP hh hT,
        vcoord_of_ne hK hcv hP hh hT (j := 0) (k := 2) (by decide),
        vcoord_sideSpace hK hcv hP hh hT 2 1 hx]
      simp
    rw [← hβ] at hpos
    refine ⟨α / β, β⁻¹, inv_pos.2 hpos, ?_⟩
    rw [← hαβ, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul, add_assoc]
    congr 1
    rw [div_eq_inv_mul]
  · rintro ⟨c, t, ht, heq⟩
    refine Submodule.mem_span_pair.2 ⟨t⁻¹ * c, t⁻¹, ?_⟩
    have hσ' : liftPt σ = t⁻¹ • (t • liftPt σ) := by
      rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [hσ', heq]
    module

/-- Uniqueness of the normalized secant point for a given `x`. -/
theorem secant_point_unique {x : ℝ × V} (hx : x ∈ sideSpace K h e 1) {σ σ' : V} {c c' t t' : ℝ}
    (hσ : σ ∈ side K e 1 ∩ K.extremePoints ℝ) (hσ0 : σ ≠ e 0)
    (hσ' : σ' ∈ side K e 1 ∩ K.extremePoints ℝ) (hσ0' : σ' ≠ e 0) (ht : 0 < t) (ht' : 0 < t')
    (heq : t • liftPt σ = c • liftPt (e 0) + liftPt (e 2) + x)
    (heq' : t' • liftPt σ' = c' • liftPt (e 0) + liftPt (e 2) + x) : σ = σ' ∧ c = c' := by
  obtain ⟨σ₀, -, huniq⟩ := secant_unique hK hcv hP hh hT hx
  have e1 := huniq σ ⟨hσ, hσ0, (secant_iff hK hcv hP hh hT hx hσ hσ0).2 ⟨c, t, ht, heq⟩⟩
  have e2 := huniq σ' ⟨hσ', hσ0', (secant_iff hK hcv hP hh hT hx hσ' hσ0').2 ⟨c', t', ht', heq'⟩⟩
  have hσσ : σ = σ' := e1.trans e2.symm
  subst hσσ
  have z0 := zero_mem (sideSpace K h e 0)
  have z2 := zero_mem (sideSpace K h e 2)
  rw [sx_eq] at heq heq'
  have a2 := congrArg (vcoord K h e 2) heq
  have a2' := congrArg (vcoord K h e 2) heq'
  rw [vcoord_cvec hK hcv hP hh hT z0 hx z2, map_smul] at a2 a2'
  have hpos := vcoord_two_pos_of_side1 hK hcv hP hh hT hσ hσ0
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, smul_eq_mul] at a2 a2'
  have htt : t = t' := by
    have := a2.trans a2'.symm
    exact mul_right_cancel₀ hpos.ne' this
  subst htt
  have a0 := congrArg (vcoord K h e 0) (heq.symm.trans heq')
  rw [vcoord_cvec hK hcv hP hh hT z0 hx z2, vcoord_cvec hK hcv hP hh hT z0 hx z2] at a0
  exact ⟨rfl, by simpa using a0⟩

/-- **Proposition 4.2(i)**, for the side `L₁₃ = side K e 1` with pole `e 0`. -/
theorem sideChartX :
    ∃ q : sideSpace K h e 1 → ℝ, q 0 = 0 ∧ (∀ x, x ≠ 0 → 0 < q x) ∧
      (∀ x, ∃! σ, σ ∈ side K e 1 ∩ K.extremePoints ℝ ∧ σ ≠ e 0 ∧
        ∃ t : ℝ, 0 < t ∧ t • liftPt σ = q x • liftPt (e 0) + liftPt (e 2) + (x : ℝ × V)) ∧
      (∀ σ ∈ side K e 1 ∩ K.extremePoints ℝ, σ ≠ e 0 →
        ∃! x : sideSpace K h e 1, ∃ t : ℝ, 0 < t ∧
          t • liftPt σ = q x • liftPt (e 0) + liftPt (e 2) + (x : ℝ × V)) := by
  have hex : ∀ x : sideSpace K h e 1, ∃ c : ℝ, ∃ σ, (σ ∈ side K e 1 ∩ K.extremePoints ℝ ∧
      σ ≠ e 0) ∧ ∃ t : ℝ, 0 < t ∧ t • liftPt σ = c • liftPt (e 0) + liftPt (e 2) + (x : ℝ × V) := by
    intro x
    obtain ⟨σ, ⟨hσ, hσ0, hmem⟩, -⟩ := secant_unique hK hcv hP hh hT x.2
    obtain ⟨c, t, ht, heq⟩ := (secant_iff hK hcv hP hh hT x.2 hσ hσ0).1 hmem
    exact ⟨c, σ, ⟨hσ, hσ0⟩, t, ht, heq⟩
  choose q σf hσf t ht heq using hex
  have z0 := zero_mem (sideSpace K h e 0)
  have z1 := zero_mem (sideSpace K h e 1)
  have z2 := zero_mem (sideSpace K h e 2)
  have he2 : e 2 ∈ side K e 1 ∩ K.extremePoints ℝ := ⟨e2_mem_side1 hK hcv hP hT, hT.1 2⟩
  have he20 : e 2 ≠ e 0 := (hT.injective hK hcv hP).ne (by decide)
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · -- `q 0 = 0`: the secant point for `x = 0` is `e 2`
    have := secant_point_unique hK hcv hP hh hT (zero_mem _) (hσf 0).1 (hσf 0).2 he2 he20 (ht 0)
      one_pos (heq 0) (c' := 0) (t' := 1) (by simp)
    exact this.2
  · intro x hx0
    obtain ⟨⟨hσ1, hσM⟩, hσ0⟩ := hσf x
    have hq : q x = t x * vcoord K h e 0 (liftPt (σf x)) := by
      have := congrArg (vcoord K h e 0) (heq x)
      rw [sx_eq, vcoord_cvec hK hcv hP hh hT z0 x.2 z2, map_smul, smul_eq_mul] at this
      simpa using this.symm
    rw [hq]
    refine mul_pos (ht x) (vcoord_pos hK hcv hP hh hT 0 hσM fun h0 => hx0 ?_)
    have hσe := eq_vertex_of_mem_sides hK hcv hP hT (j := 0) (k := 1) (m := 2) (by decide)
      (by decide) (by decide) hσM h0 hσ1
    have := heq x
    rw [hσe, sx_eq, show t x • liftPt (e 2) = cvec e 0 0 (t x) 0 0 0 by simp [cvec]] at this
    exact Subtype.ext (cvec_inj hK hcv hP hh hT z0 z1 z2 z0 x.2 z2 this).2.2.2.2.1.symm
  · intro x
    refine ⟨σf x, ⟨(hσf x).1, (hσf x).2, t x, ht x, heq x⟩, ?_⟩
    rintro σ' ⟨hσ', hσ0', t', ht', heq'⟩
    exact (secant_point_unique hK hcv hP hh hT x.2 (hσf x).1 (hσf x).2 hσ' hσ0' (ht x) ht'
      (heq x) heq').1.symm
  · intro σ hσ hσ0
    have hpos := vcoord_two_pos_of_side1 hK hcv hP hh hT hσ hσ0
    set r : ℝ × V := (vcoord K h e 2 (liftPt σ))⁻¹ • liftPt σ with hr
    have hrS : r ∈ spanLift (side K e 1) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, hσ.1, rfl⟩)
    have hrK : r ∈ spanLift K :=
      Submodule.span_mono (image_mono (lf_subset (side_isLineFace hK hcv hP hT 1))) hrS
    have ha2 : vcoord K h e 2 r = 1 := by
      rw [hr, map_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
    have hX := sideCoord_mem' hK hcv hP hh hT 1 hrK
    have hrdec : r = vcoord K h e 0 r • liftPt (e 0) + liftPt (e 2) + sideCoord K h e 1 r := by
      have h4 := (deletionMaps hK hcv hP hh hT 1).2.2.2.1 r hrS
      rw [eq_cvec hK hcv hP hh hT hrK, deletion_cvec_one hK hcv hP hh hT
        (sideCoord_mem' hK hcv hP hh hT 0 hrK) hX (sideCoord_mem' hK hcv hP hh hT 2 hrK)] at h4
      rw [sx_eq, ← ha2, h4]
      exact eq_cvec hK hcv hP hh hT hrK
    have hsec : vcoord K h e 0 r = q ⟨_, hX⟩ :=
      (secant_point_unique hK hcv hP hh hT hX hσ hσ0 (hσf ⟨_, hX⟩).1 (hσf ⟨_, hX⟩).2
        (inv_pos.2 hpos) (ht _) (by rw [← hr]; exact hrdec) (heq ⟨_, hX⟩)).2
    refine ⟨⟨_, hX⟩, ⟨_, inv_pos.2 hpos, by rw [← hr, ← hsec]; exact hrdec⟩, ?_⟩
    rintro x' ⟨t', ht', heq'⟩
    have a2 := congrArg (vcoord K h e 2) heq'
    rw [sx_eq, vcoord_cvec hK hcv hP hh hT z0 x'.2 z2, map_smul, smul_eq_mul] at a2
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at a2
    have htt : t' = (vcoord K h e 2 (liftPt σ))⁻¹ := eq_inv_of_mul_eq_one_left a2
    rw [htt, ← hr, hrdec, sx_eq, sx_eq] at heq'
    exact Subtype.ext
      (cvec_inj hK hcv hP hh hT z0 x'.2 z2 z0 hX z2 heq'.symm).2.2.2.2.1
