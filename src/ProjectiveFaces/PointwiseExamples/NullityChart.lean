module

public import ProjectiveFaces.PointwiseExamples.Alpha

/-!
# Example 8.3: rank-one projections of `ℝ⁴` near `e₀e₀ᵀ` as a graph, and the pencil there
-/

@[expose] public section

noncomputable section

open ProjectiveFacesTargets Asymptotics Filter
open scoped Topology ContDiff

namespace ProjectiveFaces.PointwiseExamples

/-- The coordinates `(X₀₁, X₀₂, X₀₃, X₁₁, X₁₂, X₁₃, X₂₂, X₂₃, X₃₃)` of `X = vvᵀ`. -/
def rankOneMap (v : U 4) : U 9 :=
  ![v 0 * v 1, v 0 * v 2, v 0 * v 3, v 1 ^ 2, v 1 * v 2, v 1 * v 3, v 2 ^ 2, v 2 * v 3, v 3 ^ 2]

/-- The symmetric matrix of trace one with the given coordinates. -/
def symOfCoord (x : U 9) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 - x 3 - x 6 - x 8, x 0, x 1, x 2;
     x 0, x 3, x 4, x 5;
     x 1, x 4, x 6, x 7;
     x 2, x 5, x 7, x 8]

/-- `St₄(ℝ)` in these coordinates: the convex hull of the `vvᵀ`, `|v| = 1`
(`nullityBody_eq_psd`: exactly the positive semidefinite matrices of trace one). -/
def nullityBody : Set (U 9) := convexHull ℝ (rankOneMap '' unitSphere 4)

/-- The function of the local graph of the extreme points at `p = e₀e₀ᵀ` over the tangent
coordinates `t = (X₀₁, X₀₂, X₀₃)`: the normal coordinates `Xᵢⱼ = tᵢtⱼ/α`, `1 ≤ i ≤ j ≤ 3`, where
`α = X₀₀ = (1 + √(1 − 4|t|²))/2`. -/
def nullityChart (t : U 3) : U 6 :=
  ![t 0 ^ 2 / alpha t, t 0 * t 1 / alpha t, t 0 * t 2 / alpha t, t 1 ^ 2 / alpha t,
    t 1 * t 2 / alpha t, t 2 ^ 2 / alpha t]

/-- The chart `x ↦ ((x₀, x₁, x₂), (x₃, …, x₈))`. -/
def nullA : U 9 ≃L[ℝ] U 3 × U 6 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (![x 0, x 1, x 2], ![x 3, x 4, x 5, x 6, x 7, x 8])
      invFun := fun z => ![z.1 0, z.1 1, z.1 2, z.2 0, z.2 1, z.2 2, z.2 3, z.2 4, z.2 5]
      map_add' := fun x y => by ext i <;> fin_cases i <;> simp
      map_smul' := fun c x => by ext i <;> fin_cases i <;> simp
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun z => by ext i <;> fin_cases i <;> rfl }

theorem nullA_symm_apply (z : U 3 × U 6) :
    nullA.symm z = ![z.1 0, z.1 1, z.1 2, z.2 0, z.2 1, z.2 2, z.2 3, z.2 4, z.2 5] := rfl

/-- The parameter domain `|t|² < 1/4`. -/
def nullΩ : Set (U 3) := {t | rsq t < 1 / 4}

/-- The window: `X₀₁² + X₀₂² + X₀₃² < 1/4` and `X₀₀ > 1/2`. -/
def nullW : Set (U 9) := {x | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 1 / 4 ∧ 1 / 2 < 1 - x 3 - x 6 - x 8}

theorem rsq_three (t : U 3) : rsq t = t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 := by
  simp [rsq, Fin.sum_univ_three]

theorem rankOneMap_e0 : rankOneMap (Pi.single 0 1) = 0 := by
  funext i; fin_cases i <;> simp [rankOneMap]

/-- The quadratic part `q(u, v)ᵢⱼ = (uᵢvⱼ + uⱼvᵢ)/2`, `i ≤ j`, of the chart. -/
def nullQ : U 3 →ₗ[ℝ] U 3 →ₗ[ℝ] U 6 :=
  LinearMap.mk₂ ℝ (fun u v => ![u 0 * v 0, (u 0 * v 1 + u 1 * v 0) / 2,
      (u 0 * v 2 + u 2 * v 0) / 2, u 1 * v 1, (u 1 * v 2 + u 2 * v 1) / 2, u 2 * v 2])
    (fun a b w => by ext i; fin_cases i <;> simp <;> ring)
    (fun c a w => by ext i; fin_cases i <;> simp <;> ring)
    (fun a w z => by ext i; fin_cases i <;> simp <;> ring)
    (fun c a w => by ext i; fin_cases i <;> simp <;> ring)

theorem nullQ_apply (u v : U 3) : nullQ u v = ![u 0 * v 0, (u 0 * v 1 + u 1 * v 0) / 2,
      (u 0 * v 2 + u 2 * v 0) / 2, u 1 * v 1, (u 1 * v 2 + u 2 * v 1) / 2, u 2 * v 2] := rfl

theorem nullQ_symm (u v : U 3) : nullQ u v = nullQ v u := by
  rw [nullQ_apply, nullQ_apply]; ext i; fin_cases i <;> simp <;> ring

theorem nullity_littleO :
    (fun t => nullityChart t - nullQ t t) =o[𝓝 0] fun t => ‖t‖ ^ 2 := by
  refine isLittleO_of_cube (C := 12) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : U 3) (by norm_num : (0 : ℝ) < 1 / 4)] with t hs
  rw [Metric.mem_ball, dist_zero_right] at hs
  have hn := norm_nonneg t
  have hr := norm_sq_bound t
  have ht : rsq t < 1 / 4 := by simp only [Nat.cast_ofNat] at hr; nlinarith
  have h4 : 12 * ‖t‖ ^ 4 ≤ 12 * ‖t‖ ^ 3 := by
    have : ‖t‖ ^ 4 ≤ ‖t‖ ^ 3 := by
      rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (by linarith)
    linarith
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  have key : ∀ a b : Fin 3, |t a * t b / alpha t - t a * t b| ≤ 12 * ‖t‖ ^ 3 := fun a b => by
    have := quot_alpha_bound ht a b; simp only [Nat.cast_ofNat] at this; linarith
  fin_cases i
  · simpa [nullityChart, nullQ_apply, sq] using key 0 0
  · convert key 0 1 using 2; simp [nullityChart, nullQ_apply]; ring
  · convert key 0 2 using 2; simp [nullityChart, nullQ_apply]; ring
  · simpa [nullityChart, nullQ_apply, sq] using key 1 1
  · convert key 1 2 using 2; simp [nullityChart, nullQ_apply]; ring
  · simpa [nullityChart, nullQ_apply, sq] using key 2 2

theorem nullQ_isBigO : (fun t : U 3 => nullQ t t) =O[𝓝 0] fun t => ‖t‖ ^ 2 := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
  rw [norm_pow, norm_norm, one_mul]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have key : ∀ a b : Fin 3, |t a * t b| ≤ ‖t‖ ^ 2 := fun a b => by
    rw [abs_mul, sq]
    exact mul_le_mul (abs_le_norm t a) (abs_le_norm t b) (abs_nonneg _) (norm_nonneg _)
  rw [Real.norm_eq_abs]
  fin_cases i
  · simpa [nullQ_apply] using key 0 0
  · convert key 0 1 using 2; simp [nullQ_apply]; ring
  · convert key 0 2 using 2; simp [nullQ_apply]; ring
  · simpa [nullQ_apply] using key 1 1
  · convert key 1 2 using 2; simp [nullQ_apply]; ring
  · simpa [nullQ_apply] using key 2 2

theorem nullityChart_zero : nullityChart 0 = 0 := by
  funext i; fin_cases i <;> simp [nullityChart]

theorem nullityChart_hasFDerivAt : HasFDerivAt nullityChart (0 : U 3 →L[ℝ] U 6) 0 :=
  hasFDerivAt_zero_of_isBigO nullityChart_zero
    ((nullity_littleO.isBigO.add nullQ_isBigO).congr_left fun s => by simp)

theorem nullity_isGraph :
    IsGraphAt ∞ (rankOneMap '' unitSphere 4) 0 nullA nullΩ nullityChart nullW := by
  have hΩ : IsOpen nullΩ := isOpen_rsq_lt
  have hcd : ContDiffOn ℝ ∞ nullityChart nullΩ := by
    intro t ht
    have ha := contDiffAt_alpha (n := 3) ht
    have hne := (alpha_pos ht).ne'
    refine ContDiffAt.contDiffWithinAt ?_
    rw [contDiffAt_pi]
    intro i
    fin_cases i <;> simp only [nullityChart] <;>
      exact ContDiffAt.div (by fun_prop) ha hne
  refine ⟨hΩ, by simp [nullΩ, rsq], hcd, ?_, ?_, ?_, ?_, ?_⟩
  · exact nullityChart_zero
  · exact nullityChart_hasFDerivAt.fderiv
  · show IsOpen ({x : U 9 | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 1 / 4} ∩
      {x : U 9 | 1 / 2 < 1 - x 3 - x 6 - x 8})
    exact IsOpen.inter (isOpen_lt (by fun_prop) (by fun_prop))
      (isOpen_lt (by fun_prop) (by fun_prop))
  · simp [nullW]; norm_num
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_image, nullW, Set.mem_ofPred_eq, zero_add]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hx1, hx2⟩
      have hv' := hv
      simp only [unitSphere, Set.mem_ofPred_eq, Fin.sum_univ_four] at hv'
      simp only [rankOneMap] at hx1 hx2
      simp at hx1 hx2
      have hv0 : 1 / 2 < v 0 ^ 2 := by linarith
      have hv0' : v 0 ≠ 0 := by rintro h; rw [h] at hv0; norm_num at hv0
      set t : U 3 := ![v 0 * v 1, v 0 * v 2, v 0 * v 3]
      have hrt : rsq t = v 0 ^ 2 * (1 - v 0 ^ 2) := by
        rw [rsq_three]; simp [t]; nlinarith
      have hα : alpha t = v 0 ^ 2 := alpha_of_eq hv0 hrt
      refine ⟨t, ?_, ?_⟩
      · show rsq t < 1 / 4
        rw [rsq_three]; simpa [t] using hx1
      · funext i
        fin_cases i <;> simp [nullA_symm_apply, nullityChart, rankOneMap, hα, t] <;>
          field_simp <;> ring
    · rintro ⟨t, ht, rfl⟩
      have hp := alpha_pos ht
      have hsq := Real.sq_sqrt hp.le
      have hs0 : Real.sqrt (alpha t) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      have hsum := rsq_div_alpha ht
      rw [rsq_three] at hsum
      refine ⟨⟨![Real.sqrt (alpha t), t 0 / Real.sqrt (alpha t), t 1 / Real.sqrt (alpha t),
        t 2 / Real.sqrt (alpha t)], ?_, ?_⟩, ?_, ?_⟩
      · simp only [unitSphere, Set.mem_ofPred_eq, Fin.sum_univ_four]
        simp [div_pow, hsq]
        rw [← hsum]; ring
      · funext i
        fin_cases i <;> simp [nullA_symm_apply, nullityChart, rankOneMap] <;> field_simp <;>
          (try simp [hsq]) <;> ring
      · have := ht; simp only [nullΩ, Set.mem_ofPred_eq, rsq_three] at this
        simpa [nullA_symm_apply] using this
      · have hg := alpha_gt ht
        simp [nullA_symm_apply, nullityChart]
        have e : t 0 ^ 2 / alpha t + t 1 ^ 2 / alpha t + t 2 ^ 2 / alpha t =
          (t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2) / alpha t := by ring
        linarith

end ProjectiveFaces.PointwiseExamples
