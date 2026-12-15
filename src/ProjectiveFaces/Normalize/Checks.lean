module

public import ProjectiveFaces.Normalize.Main

/-!
# Non-vacuity and boundary checks for the spectral and normalization statements
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Normalize.Checks

open ProjectiveFacesTargets ProjectiveFaces.Scalar ProjectiveFaces.Herm ProjectiveFaces.Spectral
  ProjectiveFaces.Normalize

/-- Both kinds of allowed pairs occur. -/
example : Allowed 2 4 ∧ Allowed 3 8 := ⟨Or.inl ⟨by norm_num, by norm_num⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- The boundary: order zero and the octonions in order two are not allowed. -/
example : ¬ Allowed 0 1 ∧ ¬ Allowed 2 8 := by
  refine ⟨?_, ?_⟩ <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega

/-- Frames exist in every model (so the frame hypotheses of `jordanAutomorphism` are satisfiable,
including in the octonionic model). -/
example : IsFrame 3 8 (diagUnit 3) ∧ IsFrame 4 4 (diagUnit 4) :=
  ⟨diagFrame (by norm_num), diagFrame (by norm_num)⟩

/-- `jordanAutomorphism` applies to the octonionic diagonal frame against itself. -/
example : ∃ g : hermSub 3 8 ≃ₗ[ℝ] hermSub 3 8, IsJordanAut g :=
  let ⟨g, hg, _⟩ := jordanAutomorphism (Or.inr ⟨rfl, rfl⟩) (diagFrame (by norm_num))
    (diagFrame (by norm_num))
  ⟨g, hg⟩

/-- The set of extreme points in `coneByIdempotents` is nonempty: `E₀₀` is a trace-one idempotent
of `Herm 2 2`, hence an extreme point of `St 2 2`. -/
example : diagUnit 2 0 ∈ Set.extremePoints ℝ (St 2 2) := by
  rw [(coneByIdempotents (n := 2) (d := 2) (Or.inl ⟨by norm_num, by norm_num⟩)).2.2.2.2.2]
  exact (diagFrame (n := 2) (d := 2) (by norm_num)).1 0

/-- The hypotheses of `normalizeSection` are satisfiable: the identity of `Herm 3 8`, the trace,
and the positive cone. -/
example : ∃ Ψ : hermSub 3 8 ≃ₗ[ℝ] hermSub 3 8,
    ∀ A : hermSub 3 8, htr (Ψ A : Mat 3) = htr (A : Mat 3) := by
  have h : Allowed 3 8 := Or.inr ⟨rfl, rfl⟩
  obtain ⟨Ψ, -, hΨ, -⟩ := normalizeSection h (LinearEquiv.refl ℝ (hermSub 3 8))
    ((htrL 3).comp (hermSub 3 8).subtype) {A | (A : Mat 3) ∈ PosCone 3 8} (fun _ => Iff.rfl)
    (fun v hv hv0 => by
      have ⟨h1, h2⟩ := tracePos h hv
      refine lt_of_le_of_ne h1 fun h0 => hv0 (Subtype.ext (h2 h0.symm))
      )
  exact ⟨Ψ, hΨ⟩

/-- A positive diagonal scaling that is not a Jordan automorphism still preserves the cone:
`diag(1, 2)` scales `E₁₁` to `4 E₁₁`. -/
example : scaleMat ![1, 2] (diagUnit 2 1) = (4 : ℝ) • diagUnit 2 1 := by
  funext a b; fin_cases a <;> fin_cases b <;> norm_num [scaleMat_apply, diagUnit]

end ProjectiveFaces.Normalize.Checks
