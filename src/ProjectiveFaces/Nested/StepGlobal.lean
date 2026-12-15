module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import ProjectiveFaces.Nested.Calculus

/-!
# Globalizing a map that is smooth near a point

A map `F` that is `C^∞` on an open set containing `θ₀` agrees near `θ₀` with a `C^∞` map `Φ` of
compact support on the whole (finite-dimensional) space; in particular every derivative of `Φ` of
order at most `n` is bounded (`exists_global_smooth`). The construction multiplies `F` by a smooth bump
function around `θ₀`.
-/

@[expose] public section

open Metric
open scoped ContDiff

namespace ProjectiveFaces.Nested

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Globalization.** If `F` is `C^∞` on an open set `U ∋ θ₀`, there are a `C^∞` map `Φ` and `δ > 0`
with `Φ = F` on `ball θ₀ δ` and with all derivatives of order at most `n` bounded. -/
theorem exists_global_smooth {F : E → G} {U : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    {θ₀ : E} (hθ₀ : θ₀ ∈ U) (n : ℕ) :
    ∃ Φ : E → G, ContDiff ℝ ∞ Φ ∧ (∃ B : ℝ, ∀ k ≤ n, ∀ z, ‖iteratedFDeriv ℝ k Φ z‖ ≤ B) ∧
      ∃ δ > 0, ∀ z ∈ ball θ₀ δ, Φ z = F z := by
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.isOpen_iff.1 hU θ₀ hθ₀
  let φ : ContDiffBump θ₀ := ⟨δ₂ / 4, δ₂ / 2, by positivity, by linarith⟩
  set Φ : E → G := fun z => φ z • F z with hΦ
  have hsupp : tsupport φ ⊆ U := by
    rw [φ.tsupport_eq]
    exact (closedBall_subset_ball (by simp [φ]; linarith)).trans hball
  have hΦC : ContDiff ℝ ∞ Φ := contDiff_smul_of_tsupport hU φ.contDiff hsupp hF
  have hΦc : HasCompactSupport Φ := φ.hasCompactSupport.smul_right
  have hb : ∀ k : ℕ, ∃ B, 0 ≤ B ∧ ∀ z, ‖iteratedFDeriv ℝ k Φ z‖ ≤ B := fun k =>
    exists_bound_of_compact (hΦC.continuous_iteratedFDeriv (by exact_mod_cast le_top))
      (hΦc.iteratedFDeriv k)
  choose B hB0 hB using hb
  refine ⟨Φ, hΦC, ⟨∑ k ∈ Finset.range (n + 1), B k, fun k hk z => ?_⟩, δ₂ / 4, by positivity,
    fun z hz => ?_⟩
  · refine (hB k z).trans ?_
    exact Finset.single_le_sum (f := B) (fun i _ => hB0 i) (Finset.mem_range.2 (by omega))
  · have : φ z = 1 := φ.one_of_mem_closedBall (ball_subset_closedBall hz)
    simp [hΦ, this]

end ProjectiveFaces.Nested
