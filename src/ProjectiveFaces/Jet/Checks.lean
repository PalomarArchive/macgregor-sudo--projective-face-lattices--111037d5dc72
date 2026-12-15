module

public import ProjectiveFaces.Graph.Ambient
public import ProjectiveFaces.Jet.Package
public import ProjectiveFaces.Jet.Taylor

/-!
# Checks: a concrete local graph and degenerate values

* A coordinate plane is a smooth local graph (with the zero function) at the origin, so the
  hypotheses of `graphChange`, `chartIndependent`, `tangent` and `graphTaylor` are satisfiable.
* Degenerate values: the zero graph has first normal space `0` and satisfies (iii) exactly when
  there are no normal coordinates; in tangent dimension zero condition (i) holds vacuously and
  condition (ii) fails (a nonzero `0 × 0` matrix does not exist).
-/

@[expose] public section

namespace ProjectiveFaces.Jet

open ProjectiveFacesTargets ProjectiveFaces.Graph

/-- The coordinate plane `ℝ² × 0` in `ℝ² × ℝ¹`. -/
def flatPlane : Set (U 2 × U 1) := Set.range fun s : U 2 => ((s, 0) : U 2 × U 1)

theorem flatPlane_isGraph :
    IsGraphAt ⊤ flatPlane 0 (ContinuousLinearEquiv.refl ℝ (U 2 × U 1)) Set.univ
      (fun _ => (0 : U 1)) Set.univ := by
  refine ⟨isOpen_univ, trivial, contDiffOn_const, rfl, by simp, isOpen_univ, trivial, ?_⟩
  ext x
  simp [flatPlane]

theorem flatPlane_graphAt : GraphAt ⊤ flatPlane 0 2 1 (fun _ => (0 : U 1)) :=
  ⟨_, _, _, flatPlane_isGraph⟩

/-- Non-vacuity: the hypotheses of `graphChange` and `chartIndependent` hold for a concrete set. -/
example : ∃ (P : U 2 ≃L[ℝ] U 2) (S : U 1 ≃L[ℝ] U 1) (ψ : U 2 → U 2), ψ 0 = 0 ∧
    HasFDerivAt ψ (P : U 2 →L[ℝ] U 2) 0 ∧ ContDiffAt ℝ ⊤ ψ 0 ∧
    (∀ᶠ s in nhds 0, (fun _ => (0 : U 1)) (ψ s) = S ((fun _ => (0 : U 1)) s)) ∧
    ∀ u v, secondDeriv (fun _ : U 2 => (0 : U 1)) u v =
      S (secondDeriv (fun _ : U 2 => (0 : U 1)) (P.symm u) (P.symm v)) :=
  graphChange le_top flatPlane_graphAt flatPlane_graphAt

example : CondIII (fun _ : U 2 => (0 : U 1)) ↔ CondIII (fun _ : U 2 => (0 : U 1)) :=
  (chartIndependent le_top flatPlane_graphAt flatPlane_graphAt).2.2.2.2.1

example : graphTangent (ContinuousLinearEquiv.refl ℝ (U 2 × U 1)) =
    graphTangent (ContinuousLinearEquiv.refl ℝ (U 2 × U 1)) :=
  tangent le_top flatPlane_isGraph flatPlane_isGraph

theorem secondDeriv_const {m b : ℕ} (c : U b) : secondDeriv (fun _ : U m => c) = 0 := by
  simp [secondDeriv]

theorem firstNormal_const {m b : ℕ} (c : U b) : firstNormal (fun _ : U m => c) = ⊥ := by
  simp [firstNormal, secondDeriv_const]

/-- Junk check: the zero graph satisfies (iii) exactly when there are no normal coordinates. -/
theorem condIII_const_iff {m b : ℕ} (c : U b) : CondIII (fun _ : U m => c) ↔ b = 0 := by
  rw [condIII_iff, firstNormal_const]
  constructor
  · intro h
    have := congrArg (fun K : Submodule ℝ (U b) => Module.finrank ℝ K) h
    simpa using this.symm
  · rintro rfl
    exact Subsingleton.elim _ _

/-- Junk check: in tangent dimension zero condition (i) holds for every `k`. -/
theorem condI_dim_zero {b : ℕ} (f : U 0 → U b) (k : ℕ) : CondI f k :=
  fun _ _ hQ => absurd (Matrix.ext fun i => i.elim0) hQ.1

/-- Junk check: in tangent dimension zero condition (ii) fails. -/
theorem not_condII_dim_zero {b : ℕ} (f : U 0 → U b) : ¬ CondII f := by
  intro h
  obtain ⟨Q, -, hQ, -⟩ := h 0
  exact hQ.1 (Matrix.ext fun i => i.elim0)

end ProjectiveFaces.Jet
