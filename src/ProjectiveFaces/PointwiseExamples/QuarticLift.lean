module

public import ProjectiveFaces.PointwiseExamples.Alpha

/-!
# Example 8.1: a graph over the Veronese surface, near the point over `e₂`

For a smooth `h : ℝ⁵ → ℝ` let `M_h = {(X(u), h(X(u))) : u ∈ S²} ⊂ ℝ⁶`, where
`X(u) = (u₀², u₁², u₀u₁, u₀u₂, u₁u₂)` are the affine coordinates of `uuᵀ` on the trace-one
hyperplane of `Sym₃`. Near the point over `e₂` (where `X = 0`), in the tangent coordinates
`t = (X₀₂, X₁₂)`, `M_h` is the graph of
`f(t) = (t₀²/α, t₁²/α, t₀t₁/α, h(Z(t)) − h(0) − Dh(0) Z(t))`, `Z(t) = (t₀²/α, t₁²/α, t₀t₁/α, t₀, t₁)`,
`α = (1 + √(1 − 4|t|²))/2`. The first three components already give every binary quadratic
form as a Hessian in the pencil.
-/

@[expose] public section

noncomputable section

open ProjectiveFacesTargets Asymptotics Filter
open scoped Topology ContDiff

namespace ProjectiveFaces.PointwiseExamples

/-- The affine coordinates `(X₀₀, X₁₁, X₀₁, X₀₂, X₁₂)` of `uuᵀ`. -/
def veroCoord (u : U 3) : U 5 := ![u 0 ^ 2, u 1 ^ 2, u 0 * u 1, u 0 * u 2, u 1 * u 2]

/-- The point of `ℝ⁶ = ℝ⁵ × ℝ` with coordinates `(z, y)`. -/
def pt (z : U 5) (y : ℝ) : U 6 := ![z 0, z 1, z 2, z 3, z 4, y]

/-- The first five coordinates. -/
def first5 : U 6 →L[ℝ] U 5 :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castSucc i)

theorem first5_eq (x : U 6) : first5 x = ![x 0, x 1, x 2, x 3, x 4] := by
  funext i; fin_cases i <;> rfl

theorem first5_pt (z : U 5) (y : ℝ) : first5 (pt z y) = z := by
  funext i; fin_cases i <;> rfl

/-- `M_h`. -/
def liftH (h : U 5 → ℝ) : Set (U 6) :=
  (fun u => pt (veroCoord u) (h (veroCoord u))) '' unitSphere 3

/-- `Z(t)`: the coordinates `X(u)` of the point with tangent coordinates `t`. -/
def zzv (t : U 2) : U 5 :=
  ![t 0 ^ 2 / alpha t, t 1 ^ 2 / alpha t, t 0 * t 1 / alpha t, t 0, t 1]

/-- The function of the local graph of `M_h` at the point over `e₂`. -/
def liftF (h : U 5 → ℝ) (t : U 2) : U 4 :=
  ![zzv t 0, zzv t 1, zzv t 2, h (zzv t) - h 0 - fderiv ℝ h 0 (zzv t)]

/-- The chart `x ↦ ((x₃, x₄), (x₀, x₁, x₂, x₅ − D(x₀, …, x₄)))`. -/
def liftA (D : U 5 →L[ℝ] ℝ) : U 6 ≃L[ℝ] U 2 × U 4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (![x 3, x 4], ![x 0, x 1, x 2, x 5 - D (first5 x)])
      invFun := fun z => pt ![z.2 0, z.2 1, z.2 2, z.1 0, z.1 1]
        (z.2 3 + D ![z.2 0, z.2 1, z.2 2, z.1 0, z.1 1])
      map_add' := fun x y => by ext i <;> fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i <;> fin_cases i <;> simp <;> ring
      left_inv := fun x => by funext i; fin_cases i <;> simp [pt, first5_eq]
      right_inv := fun z => by
        ext i <;> fin_cases i <;> simp [pt, first5_eq] }

theorem liftA_symm_apply (D : U 5 →L[ℝ] ℝ) (z : U 2 × U 4) :
    (liftA D).symm z = pt ![z.2 0, z.2 1, z.2 2, z.1 0, z.1 1]
      (z.2 3 + D ![z.2 0, z.2 1, z.2 2, z.1 0, z.1 1]) := rfl

/-- The window: `x₃² + x₄² < 1/4` and `1 − x₀ − x₁ > 1/2`. -/
def liftW : Set (U 6) := {x | x 3 ^ 2 + x 4 ^ 2 < 1 / 4 ∧ 1 / 2 < 1 - x 0 - x 1}

theorem rsq_two (t : U 2) : rsq t = t 0 ^ 2 + t 1 ^ 2 := by simp [rsq, Fin.sum_univ_two]

theorem veroCoord_e2 : veroCoord (Pi.single 2 1) = 0 := by
  funext i; fin_cases i <;> simp [veroCoord]

theorem zzv_zero : zzv 0 = 0 := by funext i; fin_cases i <;> simp [zzv]

theorem lift_point (h : U 5 → ℝ) (t : U 2) :
    pt 0 (h 0) + (liftA (fderiv ℝ h 0)).symm (t, liftF h t) = pt (zzv t) (h (zzv t)) := by
  have e5 : (![liftF h t 0, liftF h t 1, liftF h t 2, t 0, t 1] : U 5) = zzv t := by
    funext i; fin_cases i <;> rfl
  rw [liftA_symm_apply]
  dsimp only
  rw [e5]
  funext i; fin_cases i <;> simp [pt, liftF]

theorem contDiffAt_zzv {t : U 2} (ht : rsq t < 1 / 4) : ContDiffAt ℝ ∞ zzv t := by
  have ha := contDiffAt_alpha ht
  have hne := (alpha_pos ht).ne'
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · exact ContDiffAt.div (by fun_prop) ha hne
  · exact ContDiffAt.div (by fun_prop) ha hne
  · exact ContDiffAt.div (by fun_prop) ha hne
  · show ContDiffAt ℝ ∞ (fun x : U 2 => x 0) t; fun_prop
  · show ContDiffAt ℝ ∞ (fun x : U 2 => x 1) t; fun_prop

theorem contDiffAt_liftF {h : U 5 → ℝ} (hh : ContDiff ℝ ∞ h) {t : U 2} (ht : rsq t < 1 / 4) :
    ContDiffAt ℝ ∞ (liftF h) t := by
  have hz := contDiffAt_zzv ht
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · exact contDiffAt_pi.mp hz 0
  · exact contDiffAt_pi.mp hz 1
  · exact contDiffAt_pi.mp hz 2
  · exact ((hh.contDiffAt.comp t hz).sub contDiffAt_const).sub
      ((fderiv ℝ h 0).contDiff.contDiffAt.comp t hz)

/-- The linear part `t ↦ (0, 0, 0, t₀, t₁)` of `Z`. -/
def zLin : U 2 →L[ℝ] U 5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t => ![0, 0, 0, t 0, t 1]
      map_add' := fun x y => by funext i; fin_cases i <;> simp
      map_smul' := fun c x => by funext i; fin_cases i <;> simp }

theorem zLin_apply (t : U 2) : zLin t = ![0, 0, 0, t 0, t 1] := rfl

theorem quot_le_two {t : U 2} (ht : rsq t < 1 / 4) (a b : Fin 2) :
    |t a * t b / alpha t| ≤ 2 * ‖t‖ ^ 2 := by
  have hp := alpha_pos ht
  have hg := alpha_gt ht
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_mul]
  have h1 : |t a| * |t b| ≤ ‖t‖ ^ 2 := by
    rw [sq]; exact mul_le_mul (abs_le_norm t a) (abs_le_norm t b) (abs_nonneg _) (norm_nonneg _)
  nlinarith [sq_nonneg ‖t‖]

theorem zzv_hasFDerivAt : HasFDerivAt zzv zLin 0 := by
  have hO : (fun t => zzv t - zLin t) =O[𝓝 0] fun t => ‖t‖ ^ 2 := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : U 2) (by norm_num : (0 : ℝ) < 1 / 4)] with t hs
    rw [Metric.mem_ball, dist_zero_right] at hs
    have hr := norm_sq_bound t
    have ht : rsq t < 1 / 4 := by
      simp only [Nat.cast_ofNat] at hr; nlinarith [norm_nonneg t]
    rw [norm_pow, norm_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    fin_cases i
    · simpa [zzv, zLin_apply, sq] using quot_le_two ht 0 0
    · simpa [zzv, zLin_apply, sq] using quot_le_two ht 1 1
    · simpa [zzv, zLin_apply] using quot_le_two ht 0 1
    · simp [zzv, zLin_apply]
    · simp [zzv, zLin_apply]
  have h0 : zzv 0 - zLin 0 = 0 := by simp [zzv_zero]
  have := (hasFDerivAt_zero_of_isBigO h0 hO).add zLin.hasFDerivAt
  simpa using this

theorem liftF_hasFDerivAt {h : U 5 → ℝ} (hh : ContDiff ℝ ∞ h) :
    HasFDerivAt (liftF h) (0 : U 2 →L[ℝ] U 4) 0 := by
  have hz := zzv_hasFDerivAt
  have hh0 : HasFDerivAt h (fderiv ℝ h 0) (zzv 0) := by
    rw [zzv_zero]
    exact (hh.differentiable (by simp)).differentiableAt.hasFDerivAt
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) 0).hasFDerivAt.comp
      0 hz).congr_fderiv (by ext t; simp [zLin_apply])
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) 1).hasFDerivAt.comp
      0 hz).congr_fderiv (by ext t; simp [zLin_apply])
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) 2).hasFDerivAt.comp
      0 hz).congr_fderiv (by ext t; simp [zLin_apply])
  · have h1 := ((hh0.comp 0 hz).sub_const (h 0)).sub ((fderiv ℝ h 0).hasFDerivAt.comp 0 hz)
    exact h1.congr_fderiv (by ext t; simp)

theorem lift_isGraph {h : U 5 → ℝ} (hh : ContDiff ℝ ∞ h) :
    IsGraphAt ∞ (liftH h) (pt 0 (h 0)) (liftA (fderiv ℝ h 0)) {t | rsq t < 1 / 4} (liftF h)
      liftW := by
  refine ⟨isOpen_rsq_lt, by simp [rsq], fun t ht => (contDiffAt_liftF hh ht).contDiffWithinAt,
    ?_, (liftF_hasFDerivAt hh).fderiv, ?_, ?_, ?_⟩
  · funext i; fin_cases i <;> simp [liftF, zzv_zero]
  · show IsOpen ({x : U 6 | x 3 ^ 2 + x 4 ^ 2 < 1 / 4} ∩ {x : U 6 | 1 / 2 < 1 - x 0 - x 1})
    exact IsOpen.inter (isOpen_lt (by fun_prop) (by fun_prop))
      (isOpen_lt (by fun_prop) (by fun_prop))
  · simp [liftW, pt]; norm_num
  · ext x
    simp only [Set.mem_inter_iff, liftH, Set.mem_image, liftW, Set.mem_ofPred_eq, lift_point]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hx1, hx2⟩
      have hv' := hv
      simp only [unitSphere, Set.mem_ofPred_eq, Fin.sum_univ_three] at hv'
      simp only [pt, veroCoord] at hx1 hx2
      simp at hx1 hx2
      have hv2 : 1 / 2 < v 2 ^ 2 := by linarith
      have hv2' : v 2 ≠ 0 := by rintro h; rw [h] at hv2; norm_num at hv2
      set t : U 2 := ![v 0 * v 2, v 1 * v 2]
      have hrt : rsq t = v 2 ^ 2 * (1 - v 2 ^ 2) := by
        rw [rsq_two]; simp [t]; nlinarith
      have hα : alpha t = v 2 ^ 2 := alpha_of_eq hv2 hrt
      have hzz : zzv t = veroCoord v := by
        funext i
        fin_cases i <;> simp [zzv, veroCoord, hα, t] <;> field_simp <;> ring
      refine ⟨t, ?_, ?_⟩
      · show rsq t < 1 / 4
        rw [rsq_two]; simpa [t] using hx1
      · rw [hzz]
    · rintro ⟨t, ht, rfl⟩
      have hp := alpha_pos ht
      have hsq := Real.sq_sqrt hp.le
      have hs0 : Real.sqrt (alpha t) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      have hsum := rsq_div_alpha ht
      rw [rsq_two] at hsum
      set v : U 3 := ![t 0 / Real.sqrt (alpha t), t 1 / Real.sqrt (alpha t),
        Real.sqrt (alpha t)]
      have hzz : veroCoord v = zzv t := by
        funext i
        fin_cases i <;> simp [zzv, veroCoord, v] <;> field_simp <;> (try simp [hsq]) <;> ring
      refine ⟨⟨v, ?_, by rw [hzz]⟩, ?_, ?_⟩
      · simp only [unitSphere, Set.mem_ofPred_eq, Fin.sum_univ_three]
        simp [v, div_pow, hsq]
        rw [← hsum]; ring
      · have := ht; simp only [Set.mem_ofPred_eq, rsq_two] at this
        simpa [pt, zzv] using this
      · have hg := alpha_gt ht
        simp [pt, zzv]
        have e : t 0 ^ 2 / alpha t + t 1 ^ 2 / alpha t = (t 0 ^ 2 + t 1 ^ 2) / alpha t := by
          ring
        linarith

/-! ### The pencil -/

/-- The first three coordinates. -/
def first3 : U 4 →L[ℝ] U 3 :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castSucc i)

/-- The quadratic part `q(u, v) = (u₀v₀, u₁v₁, (u₀v₁ + u₁v₀)/2)` of the first three components. -/
def liftQ : U 2 →ₗ[ℝ] U 2 →ₗ[ℝ] U 3 :=
  LinearMap.mk₂ ℝ (fun u v => ![u 0 * v 0, u 1 * v 1, (u 0 * v 1 + u 1 * v 0) / 2])
    (fun a b w => by ext i; fin_cases i <;> simp <;> ring)
    (fun c a w => by ext i; fin_cases i <;> simp <;> ring)
    (fun a w z => by ext i; fin_cases i <;> simp <;> ring)
    (fun c a w => by ext i; fin_cases i <;> simp <;> ring)

theorem liftQ_apply (u v : U 2) :
    liftQ u v = ![u 0 * v 0, u 1 * v 1, (u 0 * v 1 + u 1 * v 0) / 2] := rfl

theorem first3_liftF (h : U 5 → ℝ) (t : U 2) :
    first3 (liftF h t) = ![t 0 ^ 2 / alpha t, t 1 ^ 2 / alpha t, t 0 * t 1 / alpha t] := by
  funext i; fin_cases i <;> rfl

theorem lift_littleO (h : U 5 → ℝ) :
    (fun t => first3 (liftF h t) - liftQ t t) =o[𝓝 0] fun t => ‖t‖ ^ 2 := by
  refine isLittleO_of_cube (C := 8) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : U 2) (by norm_num : (0 : ℝ) < 1 / 4)] with t hs
  rw [Metric.mem_ball, dist_zero_right] at hs
  have hn := norm_nonneg t
  have hr := norm_sq_bound t
  have ht : rsq t < 1 / 4 := by simp only [Nat.cast_ofNat] at hr; nlinarith
  have h4 : 8 * ‖t‖ ^ 4 ≤ 8 * ‖t‖ ^ 3 := by
    have : ‖t‖ ^ 4 ≤ ‖t‖ ^ 3 := by
      rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (by linarith)
    linarith
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs, first3_liftF]
  have key : ∀ a b : Fin 2, |t a * t b / alpha t - t a * t b| ≤ 8 * ‖t‖ ^ 3 := fun a b => by
    have := quot_alpha_bound ht a b; simp only [Nat.cast_ofNat] at this; linarith
  fin_cases i
  · simpa [liftQ_apply, sq] using key 0 0
  · simpa [liftQ_apply, sq] using key 1 1
  · convert key 0 1 using 2; simp [liftQ_apply]; ring

theorem lift_secondDeriv {h : U 5 → ℝ} (hh : ContDiff ℝ ∞ h) (u v : U 2) :
    first3 (secondDeriv (liftF h) u v) = (2 : ℝ) • liftQ u v := by
  have hc : ContDiffAt ℝ 2 (liftF h) 0 :=
    (contDiffAt_liftF hh (by simp [rsq])).of_le two_le_infty
  rw [← secondDeriv_clm hc first3]
  have hD := (first3.hasFDerivAt.comp 0 (liftF_hasFDerivAt hh))
  refine secondDeriv_of_isLittleO (first3.contDiff.contDiffAt.comp 0 hc) ?_ ?_ liftQ
    (fun a b => by rw [liftQ_apply, liftQ_apply]; ext i; fin_cases i <;> simp <;> ring)
    (lift_littleO h) u v
  · simp [first3_liftF]
  · rw [hD.fderiv]; simp

/-- Every symmetric `2 × 2` matrix is a Hessian in the pencil of `liftF h`. -/
theorem lift_pencil_all {h : U 5 → ℝ} (hh : ContDiff ℝ ∞ h) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : Q.IsSymm) : Q ∈ Set.range (pencilMat (liftF h)) := by
  have hs : Q 1 0 = Q 0 1 := hQ.apply 0 1
  refine ⟨(dotL ![Q 0 0 / 2, Q 1 1 / 2, Q 0 1]).comp first3.toLinearMap, ?_⟩
  ext i j
  simp only [pencilMat, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, lift_secondDeriv hh,
    liftQ_apply]
  fin_cases i <;> fin_cases j <;> simp [dotL_apply, Fin.sum_univ_three, hs] <;> ring

end ProjectiveFaces.PointwiseExamples
