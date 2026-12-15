module

public import ProjectiveFaces.Angles.Algebra
public import ProjectiveFaces.Angles.Chain
public import ProjectiveFaces.Norm

/-!
# The corollary after Proposition 4.3: the angle read from a chain of perspectivities

For a triangle `e` of a compact convex body whose faces form a projective plane (the paper's
`e₁, e₂, e₃` are `e 0, e 1, e 2`; `X, Y, Z` are `sideSpace K h e 1, 0, 2`), with the positive
definite forms `q_X, q_Y, q_Z` and the bilinear `μ` of Proposition 4.3
(`ProjectiveFaces.Norm.chartComposition`): for nonzero `s, t ∈ X` the closed chain of
perspectivities `L₂₃ → B_t → B_s → L₂₃` (from `e₁`, `e₃`, `e₁`; `B_x` joins `e₂` to the point
`σ_x` of `L₁₃`) lifts to a linear map fixing `e₂`, scaling `e₃` by `ρ² = q_X(t)/q_X(s)` and
acting on `Y` by `A = μ_s⁻¹ μ_t`; `R = A/ρ` is orthogonal for `b_Y`, `|det A|^{1/d} = ρ`,
`b_Y(y, R y) = cos θ q_Y(y)` and `tr R / d = cos θ = b_X(s, t)/√(q_X(s) q_X(t))`
(`perspectivityAngle`).

The route is the paper's: the lift is the composite `chainLift` of the three projections,
computed on the six-term coordinates of Lemma 4.1 (`chainLift_spec`); the formulas are the
linear algebra of a composition of quadratic forms (`angleFormulas`).
-/

@[expose] public section

namespace ProjectiveFaces.Angles

open Set Module QuadraticMap
open ProjectiveFaces.Homogeneous
open ProjectiveFaces.Incidence (IsLineFace PlaneFaces)
open ProjectiveFaces.CompactLines
open ProjectiveFaces.Projection
open ProjectiveFaces.Triangle
open ProjectiveFaces.Norm (chartComposition)
open ProjectiveFaces.PlaneMap (toQ)
open InnerProductGeometry (angle)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V}

section Plane

variable (hK : IsCompact K) (hcv : Convex ℝ K) (hP : PlaneFaces K)
  {h : Set V → (ℝ × V →ₗ[ℝ] ℝ)} (hh : IsExposingFamily K h)
include hK hcv hP hh

/-- **Corollary 4.4 (`cor:tri:angle`).** For a triangle `e`, with `X, Y, Z = sideSpace K h e 1,
0, 2`, let `q_X, q_Y, q_Z` be the positive definite side forms and `μ` the bilinear map of
Propositions 4.2–4.3 (`q_Z(μ(x, y)) = q_X(x) q_Y(y)`; the points of `L₁₃` other than `e₁` are
the rays of `q_X(x) (1, e₁) + (1, e₃) + x`, and the extreme points off `L₁₂` are the rays of
`φ(x, y) = q_X(x) (1, e₁) + q_Y(y) (1, e₂) + (1, e₃) + x + y + μ(x, y)`).

For nonzero `s, t ∈ X` with points `σ_s, σ_t` of `L₁₃`, the closed chain of perspectivities
`L₂₃ → B_t → B_s → L₂₃` (from `e₁`, `e₃`, `e₁`, with `B_x = join K (e 1) σ_x`) lifts to the
linear map `chainLift`: it sends `(1, τ)` to a positive multiple of `(1, τ')` for the image `τ'`
of each extreme point `τ` of `L₂₃`. There is exactly one `A : Y → Y` with `μ_s ∘ A = μ_t`
(`A = μ_s⁻¹ μ_t`), and the lift fixes `(1, e₂)`, scales `(1, e₃)` by `ρ² = q_X(t)/q_X(s)` and
acts on `Y` by `A`. With `ρ = √(q_X(t)/q_X(s)) > 0`, `R = ρ⁻¹ A` preserves `q_Y`,
`|det A|^{1/d} = ρ` (`d = dim Y`), `b_Y(y, R y) = cos θ q_Y(y)` and `tr R / d = cos θ`, where
`θ` is the angle between `s` and `t` for `b_X` and `cos θ = b_X(s, t)/√(q_X(s) q_X(t))`.
Polar forms are `QuadraticMap.associated` (`b(x, x) = q(x)`). -/
theorem perspectivityAngle {e : Fin 3 → V} (hT : IsTriangle K e) :
    ∃ (QX : QuadraticForm ℝ (sideSpace K h e 1)) (QY : QuadraticForm ℝ (sideSpace K h e 0))
      (QZ : QuadraticForm ℝ (sideSpace K h e 2))
      (μ : sideSpace K h e 1 →ₗ[ℝ] sideSpace K h e 0 →ₗ[ℝ] sideSpace K h e 2)
      (hX : QX.PosDef), QY.PosDef ∧ QZ.PosDef ∧ (∀ x y, QZ (μ x y) = QX x * QY y) ∧
      (∀ x, ∃! σ, σ ∈ side K e 1 ∩ K.extremePoints ℝ ∧ σ ≠ e 0 ∧
        ∃ c : ℝ, 0 < c ∧ c • liftPt σ = QX x • liftPt (e 0) + liftPt (e 2) + (x : ℝ × V)) ∧
      (∀ x y, ∃ p ∈ K.extremePoints ℝ, p ∉ side K e 2 ∧ ∃ c : ℝ, 0 < c ∧
        c • liftPt p = QX x • liftPt (e 0) + QY y • liftPt (e 1) + liftPt (e 2) +
          (x : ℝ × V) + (y : ℝ × V) + (μ x y : ℝ × V)) ∧
      ∀ s t : sideSpace K h e 1, s ≠ 0 → t ≠ 0 → ∀ σs σt : V,
        σs ∈ side K e 1 ∩ K.extremePoints ℝ → σs ≠ e 0 →
        (∃ c : ℝ, 0 < c ∧ c • liftPt σs = QX s • liftPt (e 0) + liftPt (e 2) + (s : ℝ × V)) →
        σt ∈ side K e 1 ∩ K.extremePoints ℝ → σt ≠ e 0 →
        (∃ c : ℝ, 0 < c ∧ c • liftPt σt = QX t • liftPt (e 0) + liftPt (e 2) + (t : ℝ × V)) →
        (∀ τ ∈ side K e 0 ∩ K.extremePoints ℝ, ∃ c : ℝ, 0 < c ∧
          chainLift K h e σs σt (liftPt τ) = c • liftPt (chainPersp K e σs σt τ) ∧
          chainPersp K e σs σt τ ∈ side K e 0 ∩ K.extremePoints ℝ) ∧
        ∃! A : sideSpace K h e 0 →ₗ[ℝ] sideSpace K h e 0, (∀ y, μ s (A y) = μ t y) ∧
          chainLift K h e σs σt (liftPt (e 1)) = liftPt (e 1) ∧
          chainLift K h e σs σt (liftPt (e 2)) = (QX t / QX s) • liftPt (e 2) ∧
          (∀ y : sideSpace K h e 0, chainLift K h e σs σt y = A y) ∧
          0 < √(QX t / QX s) ∧ √(QX t / QX s) ^ 2 = QX t / QX s ∧
          (∀ y, QY ((√(QX t / QX s))⁻¹ • A y) = QY y) ∧
          |LinearMap.det A| ^ (1 / (finrank ℝ (sideSpace K h e 0) : ℝ)) = √(QX t / QX s) ∧
          (∀ y, associated QY y ((√(QX t / QX s))⁻¹ • A y) =
            Real.cos (angle (toQ QX hX s) (toQ QX hX t)) * QY y) ∧
          LinearMap.trace ℝ (sideSpace K h e 0) ((√(QX t / QX s))⁻¹ • A) /
              finrank ℝ (sideSpace K h e 0) = Real.cos (angle (toQ QX hX s) (toQ QX hX t)) ∧
          Real.cos (angle (toQ QX hX s) (toQ QX hX t)) =
            associated QX s t / √(QX s * QX t) := by
  obtain ⟨QX, QY, QZ, μ, -, hX, hY, hZ, hXex, -, -, -, -, -, hex, -, -, -, hprod⟩ :=
    chartComposition hK hcv hP hh hT
  obtain ⟨d, hd1, -, hdim⟩ := finrank_sideSpace hK hcv hP hh hT
  have hYZ : finrank ℝ (sideSpace K h e 0) = finrank ℝ (sideSpace K h e 2) := by
    rw [hdim 0, hdim 2]
  refine ⟨QX, QY, QZ, μ, hX, hY, hZ, hprod, hXex, hex, ?_⟩
  intro s t hs ht σs σt hσs hσs0 ⟨cs, hcs0, hcs⟩ hσt hσt0 ⟨ct, hct0, hct⟩
  have hqs : QX s ≠ 0 := (hX s hs).ne'
  have hqt : QX t ≠ 0 := (hX t ht).ne'
  refine ⟨fun τ hτ => chainLift_persp hK hcv hP hh hT hσs hσs0
    (ne_e2_of_chart hK hcv hP hh hT hs hcs) hσt hσt0 (ne_e2_of_chart hK hcv hP hh hT ht hct) hτ,
    ?_⟩
  obtain ⟨A, hA, huniq⟩ := existsUnique_quotient hprod hX hY hYZ hs t
  obtain ⟨hr, hr2, -, hQR, -, hdet, hassoc, htr, hcos⟩ := angleFormulas hprod hX hY hs ht hA
  obtain ⟨c1, c2, c3⟩ := chainLift_spec hK hcv hP hh hT QX QY μ hex hs ht hqs hqt hσs hσs0
    hcs0 hcs hσt hσt0 hct0 hct hA
  have hdpos : 0 < finrank ℝ (sideSpace K h e 0) := by rw [hdim 0]; omega
  refine ⟨A, ⟨hA, c1, c2, c3, hr, hr2, hQR, hdet hdpos, fun y => by rw [hcos]; exact hassoc y,
    ?_, hcos⟩, fun B hB => huniq B hB.1⟩
  rw [htr, hcos]
  have : (finrank ℝ (sideSpace K h e 0) : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  field_simp

end Plane

end ProjectiveFaces.Angles
