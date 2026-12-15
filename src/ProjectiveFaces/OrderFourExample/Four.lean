module

public import ProjectiveFaces.OrderFourExample.Boundary

/-!
# Order four: the family has a boundary at its rank-one members

For the state space of order four over `ℝ` or `ℂ`, normalized at `I/4`, the segment from
`P₁ = 4 e₀ e₀*` to `P₂ = 4 e₁ e₁*` lies in the family (all its points are positive semidefinite
of trace four with `e₂, e₃` in the kernel), and `X ↦ Re X₁₁` is nonnegative on the family, zero
at `P₁` and equal to `4` at `P₂ - P₁`. So the family is not a `C¹` manifold without boundary at
`P₁`, in any dimension. Matrices carry the entrywise sup norm (`Matrix.normedAddCommGroup`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.OrderFourExample

open ProjectiveFacesTargets Matrix Set
open scoped ComplexOrder

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The standard basis vector. -/
def bas (i : Fin 4) : Fin 4 → 𝕜 := Pi.single i 1

theorem bas_dot (i j : Fin 4) : star (bas (𝕜 := 𝕜) i) ⬝ᵥ bas j = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [bas]
  · simp [bas, h, Ne.symm h, Pi.single_apply, dotProduct]

/-- The rank-one member `4 e₀ e₀*`. -/
def P₁ : Matrix (Fin 4) (Fin 4) 𝕜 := (4 : ℝ) • pure (bas 0)

/-- The rank-one member `4 e₁ e₁*`. -/
def P₂ : Matrix (Fin 4) (Fin 4) 𝕜 := (4 : ℝ) • pure (bas 1)

theorem seg_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (P₁ : Matrix (Fin 4) (Fin 4) 𝕜) + t • (P₂ - P₁) ∈ famE 𝕜 (Fin 4) := by
  have heq : (P₁ : Matrix (Fin 4) (Fin 4) 𝕜) + t • (P₂ - P₁) =
      ((1 - t) * 4) • pure (bas 0) + (t * 4) • pure (bas 1) := by
    simp only [P₁, P₂]; module
  rw [heq, famE_eq]
  have hpsd : (((1 - t) * 4) • pure (bas (𝕜 := 𝕜) 0) + (t * 4) • pure (bas 1)).PosSemidef :=
    ((pure_posSemidef _).smul (by nlinarith [ht.2])).add ((pure_posSemidef _).smul
      (by nlinarith [ht.1]))
  refine ⟨hpsd, ?_, bas 2, bas 3, by simp [bas_dot], by simp [bas_dot], by simp [bas_dot], ?_, ?_⟩
  · rw [trace_add, trace_smul, trace_smul, trace_pure, trace_pure, bas_dot, bas_dot]
    simp only [ite_true, map_add, RCLike.smul_re, RCLike.one_re, Fintype.card_fin]
    push_cast; ring
  · rw [add_mulVec, smul_mulVec, smul_mulVec, pure_mulVec, pure_mulVec, bas_dot, bas_dot]; simp
  · rw [add_mulVec, smul_mulVec, smul_mulVec, pure_mulVec, pure_mulVec, bas_dot, bas_dot]; simp

theorem P₁_mem : (P₁ : Matrix (Fin 4) (Fin 4) 𝕜) ∈ famE 𝕜 (Fin 4) := by
  simpa using seg_mem (𝕜 := 𝕜) (t := 0) ⟨le_rfl, zero_le_one⟩

/-- The functional `X ↦ Re X₁₁`. -/
def phi11 : Matrix (Fin 4) (Fin 4) 𝕜 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun X => RCLike.re (X 1 1)
      map_add' := fun X Y => by simp
      map_smul' := fun r X => by simp [RCLike.smul_re] } 1
    fun X => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, one_mul]
      exact (RCLike.abs_re_le_norm _).trans (Matrix.norm_apply_le_norm X)

theorem phi11_apply (X : Matrix (Fin 4) (Fin 4) 𝕜) : phi11 X = RCLike.re (X 1 1) := rfl

/-- **The family is not a `C¹` manifold without boundary at `4 e₀ e₀*`.** -/
theorem not_graphAt_P₁ {j : WithTop ℕ∞} (hj : 1 ≤ j) {m b : ℕ} (f : U m → U b) :
    ¬ GraphAt j (famE 𝕜 (Fin 4)) P₁ m b f := by
  refine not_graphAt_of_halfSegment (D := P₂ - P₁) phi11 (fun t ht => seg_mem ht) ?_ ?_ ?_ hj f
  · intro x hx
    rw [famE_eq] at hx
    show 0 ≤ RCLike.re (x 1 1); exact (RCLike.nonneg_iff.1 (hx.1.diag_nonneg (i := 1))).1
  · show RCLike.re ((P₁ : Matrix (Fin 4) (Fin 4) 𝕜) 1 1) = 0
    simp [P₁, pure, bas, Matrix.smul_apply, vecMulVec_apply]
  · show 0 < RCLike.re ((P₂ - P₁ : Matrix (Fin 4) (Fin 4) 𝕜) 1 1)
    simp [P₁, P₂, pure, bas, Matrix.smul_apply, vecMulVec_apply, RCLike.smul_re]

theorem not_embedded {j : WithTop ℕ∞} (hj : 1 ≤ j) (m : ℕ) :
    ¬ Embedded j (famE 𝕜 (Fin 4)) m := fun h => by
  obtain ⟨b, f, hf⟩ := h _ P₁_mem
  exact not_graphAt_P₁ hj f hf

/-- A positive definite functional vanishes at no state. -/
theorem posDef_pos {P : Matrix (Fin 4) (Fin 4) 𝕜} (hP : P.PosDef) {ρ : Matrix (Fin 4) (Fin 4) 𝕜}
    (hρ : ρ ∈ states 𝕜 (Fin 4)) : 0 < fval P ρ := by
  refine (fval_nonneg hP.posSemidef hρ.1).lt_of_ne fun h => ?_
  have h0 := (fval_eq_zero_iff hP.posSemidef hρ.1).1 h.symm
  have : ρ = 0 := (hP.isUnit.mul_right_eq_zero).1 h0
  have h1 := hρ.2; rw [this, trace_zero] at h1; exact zero_ne_one h1

/-- Nonnegative functionals with value one at `I/4` are positive semidefinite of trace four. -/
theorem normalized_iff {P : Matrix (Fin 4) (Fin 4) 𝕜} (hH : P.IsHermitian) :
    ((∀ ρ ∈ states 𝕜 (Fin 4), 0 ≤ fval P ρ) ∧ fval P (cen 𝕜 (Fin 4)) = 1) ↔
      P.PosSemidef ∧ RCLike.re P.trace = 4 := by
  rw [fval_cen]
  constructor
  · rintro ⟨h, hc⟩
    refine ⟨posSemidef_of_nonneg hH h, ?_⟩
    simp at hc; linarith
  · rintro ⟨hP, htr⟩
    refine ⟨fun ρ hρ => fval_nonneg hP hρ.1, ?_⟩
    rw [htr]; norm_num

end ProjectiveFaces.OrderFourExample
