module

public import ProjectiveFaces.PerturbedVeronese.Cone
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Example 8.4: `dpsi ε u` is the derivative of `Ψ` at `u ≠ 0`
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.PerturbedVeronese

open ProjectiveFacesTargets

theorem psi_hasFDerivAt (ε : ℝ) {u : U 3} (hu : u ≠ 0) : HasFDerivAt (psi ε) (dpsi ε u) u := by
  have hr := (rr_pos hu).ne'
  have c : ∀ i : Fin 3, HasFDerivAt (fun x : U 3 => x i) (ContinuousLinearMap.proj i : U 3 →L[ℝ] ℝ) u :=
    fun i => hasFDerivAt_apply i u
  have hrr : HasFDerivAt rr _ u := (((c 0).pow 2).add ((c 1).pow 2)).add ((c 2).pow 2)
  have hsplit : dpsi ε u = (ContinuousLinearMap.fst ℝ ℝ (U 5) ∘L dpsi ε u).prod
      (ContinuousLinearMap.snd ℝ ℝ (U 5) ∘L dpsi ε u) := by
    ext v <;> simp
  rw [hsplit]
  refine HasFDerivAt.prodMk ?_ ?_
  · exact hrr.congr_fderiv (by ext v; simp [dpsi_apply, dpsiL, dot3]; ring)
  · rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · exact ((c 0).pow 2).congr_fderiv (by ext v; simp [dpsi_apply, dpsiL])
    · exact ((c 1).pow 2).congr_fderiv (by ext v; simp [dpsi_apply, dpsiL])
    · exact ((c 0).mul (c 1)).congr_fderiv (by ext v; simp [dpsi_apply, dpsiL])
    · exact ((c 0).mul (c 2)).congr_fderiv (by ext v; simp [dpsi_apply, dpsiL])
    · have hq : HasFDerivAt (fun x : U 3 => ε * x 0 ^ 4) _ u := ((c 0).pow 4).const_mul ε
      have hdv : HasFDerivAt (fun x : U 3 => ε * x 0 ^ 4 * (rr x)⁻¹) _ u := hq.mul ((hasFDerivAt_inv hr).comp u hrr)
      have h4 := ((c 1).mul (c 2)).add hdv
      refine h4.congr_fderiv ?_
      ext v
      simp [dpsi_apply, dpsiL, dot3, div_eq_mul_inv]
      field_simp
      simp [rr]
      left; ring

end ProjectiveFaces.PerturbedVeronese
