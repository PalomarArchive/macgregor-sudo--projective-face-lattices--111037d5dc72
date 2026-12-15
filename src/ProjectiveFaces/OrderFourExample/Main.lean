module

public import ProjectiveFaces.OrderFourExample.Proper
public import ProjectiveFaces.MomentCurve.Main

/-!
# Examples 8.7 and 8.8: the state space of order four

`rankBoundary` (Example 8.7): for `𝕜 = ℝ` or `ℂ` and `c = I/4`, the normalized nonnegative
functionals are `ρ ↦ Re tr (P ρ)` with `P` positive semidefinite of trace four; such a
functional vanishes at the pure state `ξ ξ*` exactly when `P ξ = 0`, and a positive definite `P`
vanishes at no state. The family `E` is the compact set of such `P` with an orthonormal pair in
the kernel (rank one or two), condition (a) holds, and `E` is not a `C¹` manifold without
boundary at `4 e₀ e₀*` in any dimension.

`properFamily` (Example 8.8): over `ℝ` the rank-one members `4 ψ ψᵀ` form a compact embedded
smooth `3`-manifold (`ℝP³`) inside `E`, and already contain a common zero for every pair of
distinct extreme points. The disc product and the moment-curve hull have dimension four, and a
change of the interior normalizing point is a homeomorphism of their families preserving zero
sets (`SupportBase.E_change_c`).

Matrices carry the entrywise sup norm (`Matrix.normedAddCommGroup`), used only by `GraphAt`
and `Embedded`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.OrderFourExample

open ProjectiveFacesTargets ProjectiveFaces.SupportBase Matrix Set
open scoped ComplexOrder ContDiff

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- **Example 8.7 (the manifold condition fails).** -/
theorem rankBoundary (𝕜 : Type*) [RCLike 𝕜] :
    (∀ P : Matrix (Fin 4) (Fin 4) 𝕜, P.IsHermitian →
      (((∀ ρ ∈ states 𝕜 (Fin 4), 0 ≤ fval P ρ) ∧ fval P (cen 𝕜 (Fin 4)) = 1) ↔
        P.PosSemidef ∧ RCLike.re P.trace = 4)) ∧
    (∀ P : Matrix (Fin 4) (Fin 4) 𝕜, P.PosSemidef → ∀ ξ : Fin 4 → 𝕜, star ξ ⬝ᵥ ξ = 1 →
      (fval P (pure ξ) = 0 ↔ P *ᵥ ξ = 0)) ∧
    (∀ P : Matrix (Fin 4) (Fin 4) 𝕜, P.PosDef → ∀ ρ ∈ states 𝕜 (Fin 4), 0 < fval P ρ) ∧
    (states 𝕜 (Fin 4)).extremePoints ℝ = {ρ | ∃ ξ : Fin 4 → 𝕜, star ξ ⬝ᵥ ξ = 1 ∧ ρ = pure ξ} ∧
    famE 𝕜 (Fin 4) = kerPair 𝕜 (Fin 4) ∧ IsCompact (famE 𝕜 (Fin 4)) ∧
    (∀ p ∈ (states 𝕜 (Fin 4)).extremePoints ℝ, ∀ q ∈ (states 𝕜 (Fin 4)).extremePoints ℝ, p ≠ q →
      ∃ P ∈ famE 𝕜 (Fin 4), fval P p = 0 ∧ fval P q = 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (P₁ : Matrix (Fin 4) (Fin 4) 𝕜) + t • (P₂ - P₁) ∈ famE 𝕜 (Fin 4)) ∧
    (∀ j : WithTop ℕ∞, 1 ≤ j → ∀ (m b : ℕ) (f : U m → U b),
      ¬ GraphAt j (famE 𝕜 (Fin 4)) P₁ m b f) ∧
    (∀ j : WithTop ℕ∞, 1 ≤ j → ∀ m : ℕ, ¬ Embedded j (famE 𝕜 (Fin 4)) m) := by
  refine ⟨fun P hH => normalized_iff hH,
    fun P hP ξ hξ => ⟨mulVec_eq_zero_of_fval hP hξ, fval_pure_of_mulVec⟩,
    fun P hP ρ hρ => posDef_pos hP hρ, ?_, famE_eq, isCompact_famE,
    fun p hp q hq hpq => ?_, fun t ht => seg_mem ht,
    fun j hj m b f => not_graphAt_P₁ hj f, fun j hj m => not_embedded hj m⟩
  · ext ρ
    exact ⟨extreme_pure, fun ⟨ξ, hξ, h⟩ => h ▸ pure_extreme hξ⟩
  · obtain ⟨ψ, -, hmem, h1, h2⟩ := common_zero (by simp) hp hq hpq
    exact ⟨_, hmem, h1, h2⟩

/-- **Example 8.8 (hypothesis (b) for part of the family).** -/
theorem properFamily :
    rankOneFam ℝ (Fin 4) ⊆ famE ℝ (Fin 4) ∧ IsCompact (rankOneFam ℝ (Fin 4)) ∧
    Embedded ∞ (rankOneFam ℝ (Fin 4)) 3 ∧
    (∀ p ∈ (states ℝ (Fin 4)).extremePoints ℝ, ∀ q ∈ (states ℝ (Fin 4)).extremePoints ℝ, p ≠ q →
      ∃ P ∈ rankOneFam ℝ (Fin 4), fval P p = 0 ∧ fval P q = 0) ∧
    adim DiscProduct.discs = 4 ∧ adim MomentCurve.curveHull = 4 ∧
    (∀ c' ∈ interior DiscProduct.discs, ∃ Φ : supportFamily DiscProduct.discs 0 ≃ₜ
      supportFamily DiscProduct.discs c', (∀ e, (Φ e : ℝ × U 4) = renormAt c' e) ∧
        ∀ e, zeros DiscProduct.discs (Φ e) = zeros DiscProduct.discs e) ∧
    (∀ c' ∈ interior MomentCurve.curveHull, ∃ Φ : supportFamily MomentCurve.curveHull 0 ≃ₜ
      supportFamily MomentCurve.curveHull c', (∀ e, (Φ e : ℝ × U 4) = renormAt c' e) ∧
        ∀ e, zeros MomentCurve.curveHull (Φ e) = zeros MomentCurve.curveHull e) := by
  refine ⟨rankOneFam_subset (by simp), isCompact_rankOneFam, rankOneFam_embedded,
    fun p hp q hq hpq => ?_, DiscProduct.adim_discs, MomentCurve.adim_curveHull,
    fun c' hc' => E_change_c DiscProduct.zero_mem_interior_discs hc',
    fun c' hc' => E_change_c MomentCurve.zero_mem_interior hc'⟩
  obtain ⟨ψ, hψ, -, h1, h2⟩ := common_zero (by simp) hp hq hpq
  exact ⟨_, ⟨ψ, hψ, rfl⟩, h1, h2⟩

end ProjectiveFaces.OrderFourExample
