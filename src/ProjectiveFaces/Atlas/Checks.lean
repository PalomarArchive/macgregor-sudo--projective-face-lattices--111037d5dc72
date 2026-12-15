module

public import ProjectiveFaces.Atlas.Span
public import ProjectiveFaces.Atlas.Sign
public import ProjectiveFaces.Minors.Checks

/-!
# Checks for the pivot atlas and the polynomial continuation

Non-vacuity: every main statement of `AnalyticContinuation` and `Atlas` is applied to concrete data
satisfying all its hypotheses (the octonionic plane `(3, 8)` or the real plane `(3, 1)`, the open
set of all matrices, the identity map, the trace-one idempotents themselves as the extreme set).
Boundary cases: the dimension `(n - 1) d` at order one is `0` (no truncated subtraction, since
`Allowed` forces `n ≥ 1`), the chart normalizer `tr(ξξ*)` is at least one, and the empty set is
excluded from the continuation hypothesis by the nonemptiness assumption (without it the
conclusion would fail for any nonzero constant).
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Atlas.Checks

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Spectral
  ProjectiveFaces.Minors ProjectiveFaces.Minors.Checks ProjectiveFaces.AnalyticContinuation
  ProjectiveFaces.Atlas Set

open scoped Matrix.Norms.Elementwise

theorem allowed11 : Allowed 1 1 := Or.inl ⟨le_refl 1, Or.inl rfl⟩

/-- `localPolynomial` applies (the zero polynomial on the whole space). -/
example : (0 : MvPolynomial (Fin 2) ℝ) = 0 :=
  localPolynomial 0 isOpen_univ univ_nonempty fun _ _ => by simp

/-- `localPolynomial` with a genuine use: `X₀ - X₀` vanishes on the open half-space. -/
example : (MvPolynomial.X 0 - MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) = 0 :=
  localPolynomial _ (isOpen_lt (continuous_const (y := (0 : ℝ))) (continuous_apply 0)) ⟨fun _ => 1, by simp⟩
    fun _ _ => by simp

/-- Without nonemptiness the continuation would be false: a nonzero constant vanishes on the
empty set. -/
example : ¬ ∀ x : Fin 1 → ℝ, (fun _ : Fin 1 → ℝ => (1 : ℝ)) x = 0 := by
  intro h; simpa using h 0

/-- `pivotContinue` and `openSpan` apply at `(3, 8)` with `W` all matrices. -/
example : Submodule.span ℝ (Idem 3 8 ∩ univ) = hermSub 3 8 :=
  openSpan allowed38 isOpen_univ ⟨_, e00_idem allowed38, mem_univ _⟩

example : ∀ P ∈ Idem 3 1, (0 : Mat 3 →L[ℝ] ℝ) P = 0 :=
  pivotContinue allowed31 (ContinuousLinearMap.analyticOnNhd _ _) isOpen_univ
    ⟨_, e00_idem allowed31, mem_univ _⟩ fun _ _ => rfl

/-- `minorsContinue` applies to the identity map. -/
example : ∀ A : hermSub 3 8, (A : Mat 3) ∈ rankOne 3 8 →
    ((LinearMap.id : hermSub 3 8 →ₗ[ℝ] hermSub 3 8) A : Mat 3) ∈ rankOne 3 8 :=
  minorsContinue allowed38 LinearMap.id isOpen_univ ⟨_, e00_idem allowed38, mem_univ _⟩
    fun A hA => ⟨1, A, hA.1, (one_smul ℝ _).symm⟩

/-- The pivot atlas at `(3, 8)`: the octonionic projective plane has dimension `16`. -/
example : Embedded ⊤ (Idem 3 8) 16 := (pivotAtlas allowed38).2.2.1 ⊤

/-- At order one the trace-one idempotents form a manifold of dimension `0`. -/
example : Embedded ⊤ (Idem 1 1) 0 := (pivotAtlas allowed11).2.2.1 ⊤

/-- The chart normalizer is at least one, so `pivotParam` never divides by zero. -/
example (k : Fin 3) (s : Param 3 8 k) : 1 ≤ htr (dyad (pivotVec k s)) := one_le_htr_dyad k s

/-- `graphOfParam` applies to the identity parametrization of a line. -/
example : ∃ (b : ℕ) (f : U 1 → U b), GraphAt ⊤ (univ : Set (U 1)) (id 0) 1 b f :=
  graphOfParam le_top (by simp) isOpen_univ isOpen_univ contDiffOn_id contDiffOn_id
    (mapsTo_univ _ _) (fun _ _ => rfl) (by simp) (mem_univ 0)

/-- `raySign` applies with `V = Herm₃(𝕆)`, `M = J₃(𝕆)` and `A` the identity. -/
example : (fun v => ((LinearEquiv.refl ℝ (hermSub 3 8)) v : Mat 3)) ''
      coneOf {v : hermSub 3 8 | (v : Mat 3) ∈ Idem 3 8} = PosCone 3 8 ∨
    (fun v => -((LinearEquiv.refl ℝ (hermSub 3 8)) v : Mat 3)) ''
      coneOf {v : hermSub 3 8 | (v : Mat 3) ∈ Idem 3 8} = PosCone 3 8 := by
  have hconn : IsPreconnected {v : hermSub 3 8 | (v : Mat 3) ∈ Idem 3 8} := by
    have he : Topology.IsInducing ((↑) : hermSub 3 8 → Mat 3) :=
      Topology.IsInducing.subtypeVal
    have hc := (pivotAtlas allowed38).2.1.isPreconnected
    have : Idem 3 8 ⊆ range ((↑) : hermSub 3 8 → Mat 3) := fun P hP => ⟨⟨P, hP.1⟩, rfl⟩
    have hs : ((↑) : hermSub 3 8 → Mat 3) '' {v : hermSub 3 8 | (v : Mat 3) ∈ Idem 3 8} =
        Idem 3 8 := image_preimage_eq_of_subset this
    rw [← he.isPreconnected_image, hs]; exact hc
  exact raySign allowed38 _ hconn (LinearEquiv.refl ℝ _)
    (fun p hp => ⟨p, hp, 1, one_ne_zero, (one_smul ℝ _).symm⟩)
    (fun P hP => ⟨⟨P, hP.1⟩, hP, 1, one_ne_zero, (one_smul ℝ _).symm⟩)

end ProjectiveFaces.Atlas.Checks
