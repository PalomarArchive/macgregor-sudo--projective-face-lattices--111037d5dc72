module

public import ProjectiveFaces.PointwiseExamples.Pencils

/-!
# The root `α = (1 + √(1 − 4|t|²))/2` and unit vectors

On `|t|² < 1/4`, `α` is smooth with `α² − α + |t|² = 0`, `1/2 < α ≤ 1` and `0 ≤ 1 − α ≤ 2|t|²`;
it is the coordinate `X₀₀ = v₀²` of a rank-one projection `vvᵀ` written in the tangent
coordinates `t = v₀ (v₁, v₂, …)` at `e₀e₀ᵀ`. Also: for unit vectors `v, w` and `c = v · w`,
`1 − c² = |v − c w|²` (Cauchy–Schwarz with its equality case), and a linear form on `ℝⁿ`
in terms of its values on the standard basis.
-/

@[expose] public section

noncomputable section

open ProjectiveFacesTargets Asymptotics Filter
open scoped Topology ContDiff

namespace ProjectiveFaces.PointwiseExamples

variable {n : ℕ}

/-- `|t|² = ∑ tᵢ²`. -/
def rsq (t : U n) : ℝ := ∑ i, t i ^ 2

theorem rsq_nonneg (t : U n) : 0 ≤ rsq t := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem alpha_eq (t : U n) : alpha t = (1 + Real.sqrt (1 - 4 * rsq t)) / 2 := rfl

section

variable {t : U n} (ht : rsq t < 1 / 4)
include ht

theorem sqrt_pos_of_rsq : 0 < Real.sqrt (1 - 4 * rsq t) := Real.sqrt_pos.mpr (by linarith)

theorem alpha_gt : 1 / 2 < alpha t := by
  have := sqrt_pos_of_rsq ht; rw [alpha_eq]; linarith

theorem alpha_pos : 0 < alpha t := by linarith [alpha_gt ht]

theorem alpha_sq : alpha t ^ 2 = alpha t - rsq t := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - 4 * rsq t by linarith)
  rw [alpha_eq]; nlinarith

theorem alpha_le_one : alpha t ≤ 1 := by nlinarith [alpha_sq ht, rsq_nonneg t, alpha_gt ht]

theorem one_sub_alpha_le : 1 - alpha t ≤ 2 * rsq t := by
  have h0 := rsq_nonneg t
  have h1 : 1 - 4 * rsq t ≤ Real.sqrt (1 - 4 * rsq t) := by
    have hle : 1 - 4 * rsq t ≤ 1 := by linarith
    have hnn : 0 ≤ 1 - 4 * rsq t := by linarith
    calc 1 - 4 * rsq t = Real.sqrt ((1 - 4 * rsq t) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (1 - 4 * rsq t) := Real.sqrt_le_sqrt (by nlinarith)
  rw [alpha_eq]; linarith

/-- `|t|²/α + α = 1`. -/
theorem rsq_div_alpha : rsq t / alpha t + alpha t = 1 := by
  have h := alpha_sq ht
  have hp := alpha_pos ht
  field_simp
  nlinarith

end

/-- If `|t|² = a(1 − a)` with `1/2 < a ≤ 1`, then `α = a`. -/
theorem alpha_of_eq {t : U n} {a : ℝ} (ha : 1 / 2 < a) (h : rsq t = a * (1 - a)) :
    alpha t = a := by
  rw [alpha_eq, h, show 1 - 4 * (a * (1 - a)) = (2 * a - 1) ^ 2 by ring,
    Real.sqrt_sq (by linarith)]
  ring

theorem alpha_zero : alpha (0 : U n) = 1 := by
  simp [alpha_eq, rsq]

theorem isOpen_rsq_lt : IsOpen {t : U n | rsq t < 1 / 4} :=
  isOpen_lt (by unfold rsq; fun_prop) continuous_const

theorem contDiffAt_alpha {t : U n} (ht : rsq t < 1 / 4) : ContDiffAt ℝ ∞ alpha t := by
  have h1 : ContDiffAt ℝ ∞ (fun t : U n => Real.sqrt (1 - 4 * rsq t)) t :=
    ContDiffAt.sqrt (by unfold rsq; fun_prop) (by linarith)
  exact (contDiffAt_const.add h1).div_const 2

theorem norm_sq_bound (t : U n) : rsq t ≤ n * ‖t‖ ^ 2 := by
  unfold rsq
  calc ∑ i, t i ^ 2 ≤ ∑ _i : Fin n, ‖t‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        have h := norm_le_pi_norm t i
        rw [Real.norm_eq_abs] at h
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = n * ‖t‖ ^ 2 := by simp

theorem abs_le_norm (t : U n) (i : Fin n) : |t i| ≤ ‖t‖ := by
  have h := norm_le_pi_norm t i; rwa [Real.norm_eq_abs] at h

/-- `|tᵢtⱼ/α − tᵢtⱼ| ≤ 4n‖t‖⁴` on `|t|² < 1/4`. -/
theorem quot_alpha_bound {t : U n} (ht : rsq t < 1 / 4) (i j : Fin n) :
    |t i * t j / alpha t - t i * t j| ≤ 4 * n * ‖t‖ ^ 4 := by
  have hp := alpha_pos ht
  have hg := alpha_gt ht
  have h1 := one_sub_alpha_le ht
  have h2 := alpha_le_one ht
  have hr := norm_sq_bound t
  have hi := abs_le_norm t i
  have hj := abs_le_norm t j
  have e : t i * t j / alpha t - t i * t j = t i * t j * ((1 - alpha t) / alpha t) := by
    field_simp
  rw [e, abs_mul, abs_mul]
  have hq : |(1 - alpha t) / alpha t| ≤ 2 * (2 * rsq t) := by
    rw [abs_div, abs_of_pos hp, abs_of_nonneg (by linarith), div_le_iff₀ hp]
    nlinarith [rsq_nonneg t]
  have hn := norm_nonneg t
  calc |t i| * |t j| * |(1 - alpha t) / alpha t| ≤ ‖t‖ * ‖t‖ * (2 * (2 * (n * ‖t‖ ^ 2))) := by
        exact mul_le_mul (mul_le_mul hi hj (abs_nonneg _) hn) (hq.trans (by nlinarith))
          (abs_nonneg _) (by positivity)
    _ = 4 * n * ‖t‖ ^ 4 := by ring

/-- A linear form on `ℝⁿ` in terms of its values on the standard basis. -/
theorem dual_apply_basis (e : Module.Dual ℝ (U n)) (x : U n) :
    e x = ∑ i, x i * e (Pi.single i 1) := by
  conv_lhs => rw [show x = ∑ i, x i • (Pi.single i 1 : U n) by
    ext k; simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, map_smul]

/-- For unit vectors `v`, `w` and `c = v · w`: `1 − c² = ∑ (vᵢ − c wᵢ)²`. -/
theorem one_sub_dot_sq {v w : U n} (hv : v ∈ unitSphere n) (hw : w ∈ unitSphere n) :
    1 - (∑ i, v i * w i) ^ 2 = ∑ i, (v i - (∑ k, v k * w k) * w i) ^ 2 := by
  simp only [unitSphere, Set.mem_ofPred_eq] at hv hw
  set c := ∑ k, v k * w k
  have e : ∀ i, (v i - c * w i) ^ 2 = v i ^ 2 - (2 * c) * (v i * w i) + c ^ 2 * w i ^ 2 :=
    fun i => by ring
  have : ∑ i, (v i - c * w i) ^ 2 = ∑ i, v i ^ 2 - 2 * c * ∑ i, v i * w i +
      c ^ 2 * ∑ i, w i ^ 2 := by
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [this, hv, hw]; ring

theorem eq_smul_of_dot_sq {v w : U n} (hv : v ∈ unitSphere n) (hw : w ∈ unitSphere n)
    (h : (∑ i, v i * w i) ^ 2 = 1) : v = (∑ k, v k * w k) • w := by
  have h2 := one_sub_dot_sq hv hw
  rw [h, sub_self] at h2
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp h2.symm i
    (Finset.mem_univ _)
  simp only [Pi.smul_apply, smul_eq_mul]
  nlinarith [sq_nonneg (v i - (∑ k, v k * w k) * w i)]

end ProjectiveFaces.PointwiseExamples
