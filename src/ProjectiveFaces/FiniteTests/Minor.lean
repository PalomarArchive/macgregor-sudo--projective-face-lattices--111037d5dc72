module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Smooth inversion of a minor

Let `L(p)` be a family of linear maps between finite-dimensional real normed spaces depending
`C^n` on a parameter `p`, and suppose that `L(p₀)` is injective (in coordinates: some maximal
minor of its matrix is nonzero). Then near `p₀` the maps `L(p)` remain injective and admit a
left inverse `R(p)` depending `C^n` on `p` (`invertMinor`). Consequently the solution of a
solvable linear system `L(p) z = y(p)`, whenever it exists, is the value of one `C^n` map
(`smoothNormalizedChoice`). This is how normalized coordinates and the coefficients of a
quadric are extracted smoothly from finitely many evaluations.

Construction: fix a linear left inverse `K` of `L(p₀)`; then `K L(p)` is close to the identity,
hence invertible, and `R(p) = (K L(p))⁻¹ K`. Inversion is smooth on the units of a complete
normed algebra (`contDiffAt_ringInverse`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.FiniteTests

open Set

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Inverting a minor.** If `L` is `C^n` on an open set `U₀` and `L p₀` is injective, then on
an open neighbourhood `U ⊆ U₀` of `p₀` every `L p` is injective and has a left inverse `R p`
depending `C^n` on `p`. -/
theorem invertMinor {n : WithTop ℕ∞} {L : P → E →L[ℝ] F} {U₀ : Set P} {p₀ : P}
    (hU₀ : IsOpen U₀) (hp₀ : p₀ ∈ U₀) (hL : ContDiffOn ℝ n L U₀)
    (hinj : Function.Injective (L p₀)) :
    ∃ U ⊆ U₀, IsOpen U ∧ p₀ ∈ U ∧ ∃ R : P → F →L[ℝ] E, ContDiffOn ℝ n R U ∧
      ∀ p ∈ U, (R p).comp (L p) = ContinuousLinearMap.id ℝ E ∧ Function.Injective (L p) := by
  obtain ⟨K', hK'⟩ := LinearMap.exists_leftInverse_of_injective (L p₀ : E →ₗ[ℝ] F)
    (LinearMap.ker_eq_bot.2 hinj)
  let K : F →L[ℝ] E := LinearMap.toContinuousLinearMap K'
  have hK : ∀ x, K (L p₀ x) = x := fun x => LinearMap.congr_fun hK' x
  let Mp : P → E →L[ℝ] E := fun p => K.comp (L p)
  have hM : ContDiffOn ℝ n Mp U₀ := (contDiffOn_const (c := K)).clm_comp hL
  have hM1 : Mp p₀ = 1 := by ext x; exact hK x
  let U := U₀ ∩ Mp ⁻¹' {T | IsUnit T}
  have hUo : IsOpen U := hM.continuousOn.isOpen_inter_preimage hU₀ Units.isOpen
  refine ⟨U, inter_subset_left, hUo, ⟨hp₀, by simp [hM1]⟩,
    fun p => (Ring.inverse (Mp p)).comp K, ?_, ?_⟩
  · have hinv : ContDiffOn ℝ n (fun p => Ring.inverse (Mp p)) U := by
      intro p hp
      obtain ⟨u, hu⟩ := hp.2
      have h1 : ContDiffAt ℝ n Ring.inverse ((u : E →L[ℝ] E)) := contDiffAt_ringInverse ℝ u
      rw [hu] at h1
      exact h1.comp_contDiffWithinAt p ((hM p hp.1).mono inter_subset_left)
    exact hinv.clm_comp contDiffOn_const
  · intro p hp
    have hu : IsUnit (Mp p) := hp.2
    have hRL : ((Ring.inverse (Mp p)).comp K).comp (L p) = ContinuousLinearMap.id ℝ E := by
      rw [ContinuousLinearMap.comp_assoc]
      exact Ring.inverse_mul_cancel _ hu
    refine ⟨hRL, fun x y hxy => ?_⟩
    have := congrArg ((Ring.inverse (Mp p)).comp K) hxy
    simpa [← ContinuousLinearMap.comp_apply, hRL] using this

/-- **Smooth normalized choice.** If `L` and `y` are `C^n` on an open set `U₀` and `L p₀` is
injective, then near `p₀` there is a `C^n` map `x` such that every solution `z` of
`L p z = y p` equals `x p`. -/
theorem smoothNormalizedChoice {n : WithTop ℕ∞} {L : P → E →L[ℝ] F} {y : P → F} {U₀ : Set P}
    {p₀ : P} (hU₀ : IsOpen U₀) (hp₀ : p₀ ∈ U₀) (hL : ContDiffOn ℝ n L U₀)
    (hy : ContDiffOn ℝ n y U₀) (hinj : Function.Injective (L p₀)) :
    ∃ U ⊆ U₀, IsOpen U ∧ p₀ ∈ U ∧ ∃ x : P → E, ContDiffOn ℝ n x U ∧
      ∀ p ∈ U, ∀ z : E, L p z = y p → z = x p := by
  obtain ⟨U, hU, hUo, hpU, R, hR, hRL⟩ := invertMinor hU₀ hp₀ hL hinj
  refine ⟨U, hU, hUo, hpU, fun p => R p (y p), hR.clm_apply (hy.mono hU), ?_⟩
  intro p hp z hz
  have h := congrArg (fun T : E →L[ℝ] E => T z) (hRL p hp).1
  simp only [ContinuousLinearMap.comp_apply, hz, ContinuousLinearMap.id_apply] at h
  exact h.symm

end ProjectiveFaces.FiniteTests
