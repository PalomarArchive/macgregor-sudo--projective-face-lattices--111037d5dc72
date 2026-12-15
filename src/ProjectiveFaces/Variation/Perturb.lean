module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Algebra.Order.Star.Real

/-!
# Perturbing a positive semidefinite matrix along its kernel

`psd_perturb`: if `Q` is a real positive semidefinite matrix and the symmetric matrix `R` vanishes
on the kernel of `Q`, then `Q + δ R` is positive semidefinite for some `δ > 0`. (Used in the proof
of Lemma 6.6: the line through two supports with the same kernel continues beyond the boundary.)
The proof is by compactness of the unit sphere of a complement of the kernel.
-/

@[expose] public section

namespace ProjectiveFaces.Variation

open Matrix

variable {m : ℕ}

theorem quad_add_ker {M : Matrix (Fin m) (Fin m) ℝ} (hM : Mᵀ = M) {w : Fin m → ℝ}
    (hw : M.mulVec w = 0) (y : Fin m → ℝ) :
    (w + y) ⬝ᵥ M.mulVec (w + y) = y ⬝ᵥ M.mulVec y := by
  rw [mulVec_add, hw, zero_add, add_dotProduct, dotProduct_mulVec]
  have : w ᵥ* M = 0 := by
    conv_lhs => rw [← hM]
    rw [vecMul_transpose, hw]
  rw [this, zero_dotProduct, zero_add]

theorem quad_smul (M : Matrix (Fin m) (Fin m) ℝ) (r : ℝ) (y : Fin m → ℝ) :
    (r • y) ⬝ᵥ M.mulVec (r • y) = r ^ 2 * (y ⬝ᵥ M.mulVec y) := by
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

theorem transpose_of_herm {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) : Mᵀ = M := by
  have := hM.eq
  rwa [conjTranspose_eq_transpose_of_trivial] at this

/-- **Perturbation along the kernel.** -/
theorem psd_perturb {Q R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) (hR : R.IsHermitian)
    (hker : ∀ u, Q.mulVec u = 0 → R.mulVec u = 0) :
    ∃ δ : ℝ, 0 < δ ∧ (Q + δ • R).PosSemidef := by
  classical
  have hQt : Qᵀ = Q := transpose_of_herm hQ.isHermitian
  have hRt : Rᵀ = R := transpose_of_herm hR
  set W0 := LinearMap.ker Q.mulVecLin with hW0
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl W0
  set S : Set (Fin m → ℝ) := (C : Set (Fin m → ℝ)) ∩ Metric.sphere 0 1 with hSdef
  have hScpt : IsCompact S :=
    (isCompact_sphere (0 : Fin m → ℝ) 1).inter_left C.isClosed_of_finiteDimensional
  have hpos : ∀ y ∈ S, 0 < y ⬝ᵥ Q.mulVec y := by
    intro y hy
    have hy0 : y ≠ 0 := by
      intro h0; have := hy.2; rw [h0, mem_sphere_iff_norm, sub_zero, norm_zero] at this
      exact zero_ne_one this
    refine lt_of_le_of_ne ?_ fun h0 => hy0 ?_
    · have := hQ.dotProduct_mulVec_nonneg y; simpa using this
    · have hQy : Q.mulVec y = 0 := by
        rw [← hQ.dotProduct_mulVec_zero_iff]; simpa using h0.symm
      have hyW : y ∈ W0 := by simp [hW0, hQy]
      have : y ∈ W0 ⊓ C := ⟨hyW, hy.1⟩
      rw [hC.inf_eq_bot] at this
      exact (Submodule.mem_bot ℝ).1 this
  obtain ⟨lam, hlam, ρ, hρ, hbd⟩ : ∃ lam > 0, ∃ ρ ≥ 0, ∀ y ∈ S,
      lam ≤ y ⬝ᵥ Q.mulVec y ∧ |y ⬝ᵥ R.mulVec y| ≤ ρ := by
    by_cases hSne : S.Nonempty
    · have hc1 : Continuous fun y : Fin m → ℝ => y ⬝ᵥ Q.mulVec y := by
        simp only [dotProduct, mulVec]; fun_prop
      have hc2 : Continuous fun y : Fin m → ℝ => |y ⬝ᵥ R.mulVec y| := by
        simp only [dotProduct, mulVec]; fun_prop
      obtain ⟨y0, hy0, hmin⟩ := hScpt.exists_isMinOn hSne hc1.continuousOn
      obtain ⟨y1, hy1, hmax⟩ := hScpt.exists_isMaxOn hSne hc2.continuousOn
      exact ⟨_, hpos y0 hy0, _, abs_nonneg _, fun y hy => ⟨hmin hy, hmax hy⟩⟩
    · exact ⟨1, one_pos, 0, le_rfl, fun y hy => absurd ⟨y, hy⟩ hSne⟩
  refine ⟨lam / (ρ + 1), by positivity, ?_⟩
  have hH : (Q + (lam / (ρ + 1)) • R).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_add, conjTranspose_smul, hQ.isHermitian.eq, hR.eq, star_trivial]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  simp only [star_trivial]
  obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.1
    (show x ∈ W0 ⊔ C by rw [hC.sup_eq_top]; trivial)
  have hQw : Q.mulVec w = 0 := by simpa [hW0] using hw
  have hRw : R.mulVec w = 0 := hker w hQw
  have hMw : (Q + (lam / (ρ + 1)) • R).mulVec w = 0 := by
    rw [add_mulVec, smul_mulVec, hQw, hRw, smul_zero, add_zero]
  have hMt : (Q + (lam / (ρ + 1)) • R)ᵀ = Q + (lam / (ρ + 1)) • R := by
    rw [transpose_add, transpose_smul, hQt, hRt]
  rw [quad_add_ker hMt hMw, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  by_cases hy0 : y = 0
  · simp [hy0]
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy0
  obtain ⟨h1, h2⟩ := hbd (‖y‖⁻¹ • y) ⟨C.smul_mem _ hy, by
    rw [mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (ne_of_gt hn)]⟩
  have hyz : y = ‖y‖ • (‖y‖⁻¹ • y) := by
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hn), one_smul]
  generalize hz : ‖y‖⁻¹ • y = z at h1 h2 hyz
  rw [hyz, quad_smul, quad_smul]
  have h3 : -ρ ≤ z ⬝ᵥ R.mulVec z := neg_le_of_abs_le h2
  have h4 : lam / (ρ + 1) * ρ ≤ lam := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have h5 : 0 ≤ z ⬝ᵥ Q.mulVec z + lam / (ρ + 1) * (z ⬝ᵥ R.mulVec z) := by
    have : lam / (ρ + 1) * (-ρ) ≤ lam / (ρ + 1) * (z ⬝ᵥ R.mulVec z) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have := mul_nonneg (sq_nonneg ‖y‖) h5
  nlinarith

end ProjectiveFaces.Variation
