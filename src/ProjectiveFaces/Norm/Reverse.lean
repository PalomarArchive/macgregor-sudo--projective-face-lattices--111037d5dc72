module

public import ProjectiveFaces.Charts

/-!
# The reverse map of a triangle chart

Setting of Section 4 of the paper: `K` compact convex with faces forming a projective plane, `h`
an exposing family and `e` a triangle (the paper's `e₁, e₂, e₃` are `e 0, e 1, e 2`; its
`X, Y, Z` are `sideSpace K h e 1, 0, 2`).

Interchanging `e₁` and `e₃`, the extreme points off `L₂₃` have representatives with `a₁ = 1` whose
`Y`-coordinate is `ν(x, z)` for a bilinear `ν : X × Z → Y` (`Charts.chartSwap`). Comparing this
representative with the representative `φ(x, y)` of Proposition 4.2 of the same ray gives
`ν(x, μ(x, y)) = q_X(x) y` (`reverseComposition`). A function `q` with such a reverse map is a
quadratic form (`quadratic_of_reverse`).
-/

@[expose] public section

namespace ProjectiveFaces.Norm

open Set Module
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence (IsFaceOf IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines
open ProjectiveFaces.Projection
open ProjectiveFaces.Triangle
open ProjectiveFaces.Charts

/-- **A function with a reverse map is quadratic.** If `ν (x, μ (x, y)) = q(x) y` for bilinear
`μ`, `ν` and every `x`, `y`, and `Y` has a nonzero vector, then `q` is a quadratic form: for a
linear functional `λ` with `λ(y₀) = 1`, `q(x) = λ(ν(x, μ(x, y₀)))`. -/
theorem quadratic_of_reverse {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z] (q : X → ℝ) (μ : X →ₗ[ℝ] Y →ₗ[ℝ] Z)
    (ν : X →ₗ[ℝ] Z →ₗ[ℝ] Y) (hν : ∀ x y, ν x (μ x y) = q x • y) {y₀ : Y} (hy₀ : y₀ ≠ 0) :
    ∃ Q : QuadraticForm ℝ X, ∀ x, Q x = q x := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℝ Y, φ y₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hy₀ ((Module.forall_dual_apply_eq_zero_iff ℝ y₀).1 hcon)
  let l : Module.Dual ℝ Y := (φ y₀)⁻¹ • φ
  have hl : l y₀ = 1 := by simp [l, hφ]
  let B : LinearMap.BilinMap ℝ X ℝ := (ν.compl₂ (μ.flip y₀)).compr₂ l
  refine ⟨B.toQuadraticMap, fun x => ?_⟩
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, B, LinearMap.compr₂_apply,
    LinearMap.compl₂_apply, LinearMap.flip_apply, hν, map_smul, hl, smul_eq_mul, mul_one]

theorem cvec_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (e : Fin 3 → V) (t c₀ c₁ c₂ : ℝ)
    (s₀ s₁ s₂ : ℝ × V) :
    t • cvec e c₀ c₁ c₂ s₀ s₁ s₂ = cvec e (t * c₀) (t * c₁) (t * c₂) (t • s₀) (t • s₁) (t • s₂) := by
  simp only [cvec, smul_add, smul_smul]

section Plane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

variable (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
  {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h)
include hK hcv hP hh

/-- Two positive representatives of one ray, written as six-term vectors, have proportional
coefficients. -/
theorem cvec_ray {e : Fin 3 → V} (hT : IsTriangle K e) {p : V} {t t' : ℝ}
    {c₀ c₁ c₂ d₀ d₁ d₂ : ℝ} {s₀ s₁ s₂ u₀ u₁ u₂ : ℝ × V}
    (h₀ : s₀ ∈ sideSpace K h e 0) (h₁ : s₁ ∈ sideSpace K h e 1) (h₂ : s₂ ∈ sideSpace K h e 2)
    (g₀ : u₀ ∈ sideSpace K h e 0) (g₁ : u₁ ∈ sideSpace K h e 1) (g₂ : u₂ ∈ sideSpace K h e 2)
    (hs : t • liftPt p = cvec e c₀ c₁ c₂ s₀ s₁ s₂)
    (hu : t' • liftPt p = cvec e d₀ d₁ d₂ u₀ u₁ u₂) :
    t' * c₀ = t * d₀ ∧ t' * c₁ = t * d₁ ∧ t' * c₂ = t * d₂ ∧ t' • s₀ = t • u₀ ∧
      t' • s₁ = t • u₁ ∧ t' • s₂ = t • u₂ := by
  have key : t' • cvec e c₀ c₁ c₂ s₀ s₁ s₂ = t • cvec e d₀ d₁ d₂ u₀ u₁ u₂ := by
    rw [← hs, ← hu, smul_comm]
  rw [cvec_smul, cvec_smul] at key
  exact cvec_inj hK hcv hP hh hT ((sideSpace K h e 0).smul_mem _ h₀)
    ((sideSpace K h e 1).smul_mem _ h₁) ((sideSpace K h e 2).smul_mem _ h₂)
    ((sideSpace K h e 0).smul_mem _ g₀) ((sideSpace K h e 1).smul_mem _ g₁)
    ((sideSpace K h e 2).smul_mem _ g₂) key

/-- The vertex coordinate `a_k` of a positive representative of an extreme point on the side
opposite `e k` vanishes. -/
theorem vcoord_eq_zero_of_mem_side {e : Fin 3 → V} (hT : IsTriangle K e) (k : Fin 3) {p : V}
    (hp : p ∈ side K e k) : vcoord K h e k (liftPt p) = 0 :=
  ((vcoord_eq_zero_iff hK hcv hP hh hT k (liftPt p)).2 (liftPt_mem_liftCone hp)).2

/-- **The reverse map** (the identity in the caption of Figure 2 and the first identity of
Proposition 4.3). Let `q_X`, `q_Y` and the bilinear `μ` give representatives
`φ(x, y) = q_X(x) e₁ + q_Y(y) e₂ + e₃ + x + y + μ(x, y)` of extreme points off `L₁₂`, with `q_X`
vanishing at `0` and positive elsewhere. Then the chart with `e₁` and `e₃` interchanged
(representatives with `a₁ = 1` of the extreme points off `L₂₃`, `Y`-coordinate `ν(x, z)`) has a
bilinear `ν : X × Z → Y` with `ν(x, μ(x, y)) = q_X(x) y` for all `x`, `y`. -/
theorem reverseComposition {e : Fin 3 → V} (hT : IsTriangle K e)
    (qX : sideSpace K h e 1 → ℝ) (qY : sideSpace K h e 0 → ℝ)
    (μ : sideSpace K h e 1 →ₗ[ℝ] sideSpace K h e 0 →ₗ[ℝ] sideSpace K h e 2)
    (hX0 : qX 0 = 0) (hXpos : ∀ x, x ≠ 0 → 0 < qX x)
    (hex : ∀ x y, ∃ p ∈ K.extremePoints ℝ, p ∉ side K e 2 ∧ ∃ t : ℝ, 0 < t ∧
      t • liftPt p = qX x • liftPt (e 0) + qY y • liftPt (e 1) + liftPt (e 2) +
        (x : ℝ × V) + (y : ℝ × V) + (μ x y : ℝ × V)) :
    ∃ (qX' : sideSpace K h e 1 → ℝ) (qZ' : sideSpace K h e 2 → ℝ)
      (ν : sideSpace K h e 1 →ₗ[ℝ] sideSpace K h e 2 →ₗ[ℝ] sideSpace K h e 0),
      (∀ x z, ∃ p ∈ K.extremePoints ℝ, p ∉ side K e 0 ∧ ∃ t : ℝ, 0 < t ∧
        t • liftPt p = qX' x • liftPt (e 2) + qZ' z • liftPt (e 1) + liftPt (e 0) +
          (x : ℝ × V) + (z : ℝ × V) + (ν x z : ℝ × V)) ∧
      (∀ p ∈ K.extremePoints ℝ, p ∉ side K e 0 →
        ∃! xz : sideSpace K h e 1 × sideSpace K h e 2, ∃ t : ℝ, 0 < t ∧
          t • liftPt p = qX' xz.1 • liftPt (e 2) + qZ' xz.2 • liftPt (e 1) + liftPt (e 0) +
            (xz.1 : ℝ × V) + (xz.2 : ℝ × V) + (ν xz.1 xz.2 : ℝ × V)) ∧
      ∀ x y, ν x (μ x y) = qX x • y := by
  obtain ⟨⟨qX', qZ', ν, hex', hu'⟩, -⟩ := chartSwap hK hcv hP hh hT
  refine ⟨qX', qZ', ν, hex', hu', fun x y => ?_⟩
  by_cases hx : x = 0
  · subst hx
    simp [hX0]
  obtain ⟨p, hp, -, t, ht, hpt⟩ := hex x y
  have hφ : qX x • liftPt (e 0) + qY y • liftPt (e 1) + liftPt (e 2) + (x : ℝ × V) +
      (y : ℝ × V) + (μ x y : ℝ × V) = cvec e (qX x) (qY y) 1 y x (μ x y) := by
    simp only [cvec, one_smul]
    abel
  rw [hφ] at hpt
  have hp0 : p ∉ side K e 0 := by
    intro hps
    have h0 := vcoord_eq_zero_of_mem_side hK hcv hP hh hT 0 hps
    have h1 := congrArg (vcoord K h e 0) hpt
    rw [map_smul, h0, smul_zero, vcoord_cvec hK hcv hP hh hT y.2 x.2 (μ x y).2] at h1
    exact (hXpos x hx).ne (by simpa using h1)
  obtain ⟨⟨x', z'⟩, ⟨t', ht', hpt'⟩, -⟩ := hu' p hp hp0
  have hψ : qX' x' • liftPt (e 2) + qZ' z' • liftPt (e 1) + liftPt (e 0) + (x' : ℝ × V) +
      (z' : ℝ × V) + (ν x' z' : ℝ × V) = cvec e 1 (qZ' z') (qX' x') (ν x' z') x' z' := by
    simp only [cvec, one_smul]
    abel
  simp only at hpt'
  rw [hψ] at hpt'
  obtain ⟨e0, -, -, ey, ex, ez⟩ := cvec_ray hK hcv hP hh hT y.2 x.2 (μ x y).2 (ν x' z').2 x'.2
    z'.2 hpt hpt'
  -- `t = t' q_X(x)`, `x' = (t'/t) x`, `z' = (t'/t) μ(x, y)`
  rw [mul_one] at e0
  set c : ℝ := t' / t with hc
  have htne : t ≠ 0 := ht.ne'
  have hx' : x' = c • x := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, hc]
    rw [div_eq_mul_inv, mul_comm, ← smul_smul, ex, smul_smul, inv_mul_cancel₀ htne, one_smul]
  have hz' : z' = c • μ x y := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, hc]
    rw [div_eq_mul_inv, mul_comm, ← smul_smul, ez, smul_smul, inv_mul_cancel₀ htne, one_smul]
  rw [hx', hz'] at ey
  simp only [map_smul, LinearMap.smul_apply, smul_smul] at ey
  apply Subtype.ext
  simp only [Submodule.coe_smul] at ey ⊢
  have hq : qX x ≠ 0 := (hXpos x hx).ne'
  have ht'ne : t' ≠ 0 := ht'.ne'
  -- `t' y = t c² ν(x, μ(x, y))` with `t = t' q_X(x)` and `c = 1 / q_X(x)`
  have hcq : c = (qX x)⁻¹ := by rw [hc, ← e0]; field_simp
  rw [hcq, smul_smul] at ey
  have : t * ((qX x)⁻¹ * (qX x)⁻¹) = t' * (qX x)⁻¹ := by rw [← e0]; field_simp
  rw [this] at ey
  have := congrArg (fun v => (qX x * t'⁻¹) • v) ey
  simp only [smul_smul] at this
  rw [show qX x * t'⁻¹ * (t' * (qX x)⁻¹) = 1 by field_simp, one_smul,
    show qX x * t'⁻¹ * t' = qX x by field_simp] at this
  exact this.symm

end Plane

end ProjectiveFaces.Norm
