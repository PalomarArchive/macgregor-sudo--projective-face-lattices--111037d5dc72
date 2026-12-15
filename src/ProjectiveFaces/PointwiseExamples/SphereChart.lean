module

public import ProjectiveFaces.PointwiseExamples.Pencils

/-!
# Example 8.2: the surface, its local graph at `e₀` and the pencil there
-/

@[expose] public section

noncomputable section

open scoped ContDiff

open ProjectiveFacesTargets Asymptotics Filter
open scoped Topology

namespace ProjectiveFaces.PointwiseExamples

/-- The embedding `u ↦ (u₀, u₁, u₂, u₃, u₁² − u₂²)` of `ℝ⁴` in `ℝ⁵`. -/
def sphereMap (u : U 4) : U 5 := ![u 0, u 1, u 2, u 3, u 1 ^ 2 - u 2 ^ 2]

/-- The surface `M = {(u, u₁² − u₂²) : u ∈ S³}`. -/
def sphereSurface : Set (U 5) := sphereMap '' unitSphere 4

/-- The body `K`: the convex hull of `M`. -/
def sphereBody : Set (U 5) := convexHull ℝ sphereSurface

/-- The point `p` of `M` over `e₀ = (1, 0, 0, 0)`. -/
def spherePoint : U 5 := sphereMap (Pi.single 0 1)

/-- The exposing affine function `x ↦ 1 − u · w` (`u` the first four coordinates of `x`). -/
def sphereExpose (w : U 4) (x : U 5) : ℝ := 1 - ∑ i : Fin 4, w i * x (Fin.castSucc i)

/-- The function of the local graph of `M` at `p` over the tangent coordinates
`v = (u₁, u₂, u₃)`: the normal coordinates are `u₀ − 1 = √(1 − |v|²) − 1` and `u₁² − u₂²`. -/
def sphereChart (s : U 3) : U 2 :=
  ![Real.sqrt (1 - ∑ i, s i ^ 2) - 1, s 0 ^ 2 - s 1 ^ 2]


/-- The chart `x ↦ ((x₁, x₂, x₃), (x₀, x₄))`. -/
def sphereA : U 5 ≃L[ℝ] U 3 × U 2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (![x 1, x 2, x 3], ![x 0, x 4])
      invFun := fun z => ![z.2 0, z.1 0, z.1 1, z.1 2, z.2 1]
      map_add' := fun x y => by ext i <;> fin_cases i <;> simp
      map_smul' := fun c x => by ext i <;> fin_cases i <;> simp
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun z => by ext i <;> fin_cases i <;> rfl }

theorem sphereA_symm_apply (z : U 3 × U 2) :
    sphereA.symm z = ![z.2 0, z.1 0, z.1 1, z.1 2, z.2 1] := rfl

/-- The parameter domain `|v| < 1`. -/
def sphereΩ : Set (U 3) := {s | ∑ i, s i ^ 2 < 1}

/-- The window `u₀ > 0`. -/
def sphereW : Set (U 5) := {x | 0 < x 0}

theorem sum_three (s : U 3) : ∑ i, s i ^ 2 = s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 := by
  simp [Fin.sum_univ_three]

theorem sum_mul_left' {n : ℕ} (c : ℝ) (a w : U n) :
    ∑ x, c * a x * w x = c * ∑ x, a x * w x := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem sum_mul_mid {n : ℕ} (c : ℝ) (a w : U n) :
    ∑ x, a x * c * w x = c * ∑ x, a x * w x := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- The quadratic part `q(u, v) = (−u·v/2, u₀v₀ − u₁v₁)` of the chart. -/
def sphereQ : U 3 →ₗ[ℝ] U 3 →ₗ[ℝ] U 2 :=
  LinearMap.mk₂ ℝ (fun u v => ![-(∑ i, u i * v i) / 2, u 0 * v 0 - u 1 * v 1])
    (fun a b w => by ext i; fin_cases i <;> simp [add_mul, Finset.sum_add_distrib] <;> ring)
    (fun c a w => by
      ext i; fin_cases i <;> simp [mul_assoc, mul_left_comm] <;> (try rw [← Finset.mul_sum]) <;>
        ring)
    (fun a w z => by ext i; fin_cases i <;> simp [mul_add, Finset.sum_add_distrib] <;> ring)
    (fun c a w => by
      ext i; fin_cases i <;> simp [mul_assoc, mul_left_comm] <;> (try rw [← Finset.mul_sum]) <;>
        ring)

theorem sphereQ_apply (u v : U 3) :
    sphereQ u v = ![-(∑ i, u i * v i) / 2, u 0 * v 0 - u 1 * v 1] := rfl

theorem sphereQ_symm (u v : U 3) : sphereQ u v = sphereQ v u := by
  rw [sphereQ_apply, sphereQ_apply]
  ext i; fin_cases i <;> simp [mul_comm]

theorem sqrt_taylor {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) :
    |Real.sqrt (1 - r) - 1 + r / 2| ≤ r ^ 2 := by
  have hy := Real.sqrt_nonneg (1 - r)
  have hy2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - r by linarith)
  set y := Real.sqrt (1 - r)
  have hprod : (1 - r / 2 - y) * (1 - r / 2 + y) = r ^ 2 / 4 := by nlinarith
  have hden : 1 / 2 ≤ 1 - r / 2 + y := by linarith
  have hnn : 0 ≤ 1 - r / 2 - y := by
    by_contra h; push Not at h; nlinarith [sq_nonneg r]
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg r]

theorem sq_le_norm_sq {n : ℕ} (s : U n) (i : Fin n) : s i ^ 2 ≤ ‖s‖ ^ 2 := by
  have h := norm_le_pi_norm s i
  rw [Real.norm_eq_abs] at h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem sum_sq_le {n : ℕ} (s : U n) : ∑ i, s i ^ 2 ≤ n * ‖s‖ ^ 2 := by
  calc ∑ i, s i ^ 2 ≤ ∑ _i : Fin n, ‖s‖ ^ 2 := Finset.sum_le_sum fun i _ => sq_le_norm_sq s i
    _ = n * ‖s‖ ^ 2 := by simp

theorem sphere_littleO :
    (fun s => sphereChart s - sphereQ s s) =o[𝓝 0] fun s => ‖s‖ ^ 2 := by
  refine isLittleO_of_cube (C := 9) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : U 3) (by norm_num : (0 : ℝ) < 1 / 3)] with s hs
  rw [Metric.mem_ball, dist_zero_right] at hs
  have hr0 : 0 ≤ ∑ i, s i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hr := sum_sq_le s
  have hn := norm_nonneg s
  simp only [Nat.cast_ofNat] at hr
  have hr1 : ∑ i, s i ^ 2 ≤ 1 / 2 := by nlinarith
  have key := sqrt_taylor hr0 hr1
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  fin_cases i
  · simp only [sphereChart, sphereQ_apply, Pi.sub_apply, Real.norm_eq_abs]
    simp only [Fin.zero_eta, Matrix.cons_val_zero]
    have e : ∑ i, s i * s i = ∑ i, s i ^ 2 := Finset.sum_congr rfl fun i _ => by ring
    rw [e, show Real.sqrt (1 - ∑ i, s i ^ 2) - 1 - -(∑ i, s i ^ 2) / 2 =
      Real.sqrt (1 - ∑ i, s i ^ 2) - 1 + (∑ i, s i ^ 2) / 2 by ring]
    refine key.trans ?_
    have : (∑ i, s i ^ 2) ^ 2 ≤ (3 * ‖s‖ ^ 2) ^ 2 := pow_le_pow_left₀ hr0 hr 2
    nlinarith [pow_le_pow_left₀ hn hs.le 3]
  · simp [sphereChart, sphereQ_apply, sq]

theorem sphereQ_isBigO : (fun s : U 3 => sphereQ s s) =O[𝓝 0] fun s => ‖s‖ ^ 2 := by
  refine IsBigO.of_bound 2 (Eventually.of_forall fun s => ?_)
  have hr0 : 0 ≤ ∑ i, s i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hr := sum_sq_le s
  simp only [Nat.cast_ofNat] at hr
  rw [norm_pow, norm_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have h0 := sq_le_norm_sq s 0
  have h1 := sq_le_norm_sq s 1
  have e : ∑ i, s i * s i = ∑ i, s i ^ 2 := Finset.sum_congr rfl fun i _ => by ring
  fin_cases i
  · simp only [sphereQ_apply, Fin.zero_eta, Matrix.cons_val_zero, Real.norm_eq_abs, e]
    rw [abs_le]; constructor <;> nlinarith
  · simp only [sphereQ_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      Real.norm_eq_abs]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (s 0), sq_nonneg (s 1)]

theorem sphereChart_hasFDerivAt : HasFDerivAt sphereChart (0 : U 3 →L[ℝ] U 2) 0 := by
  apply hasFDerivAt_zero_of_isBigO
  · funext i; fin_cases i <;> simp [sphereChart]
  · exact (sphere_littleO.isBigO.add sphereQ_isBigO).congr_left fun s => by simp

theorem sphere_isGraph :
    IsGraphAt ∞ sphereSurface spherePoint sphereA sphereΩ sphereChart sphereW := by
  have hΩ : IsOpen sphereΩ := isOpen_lt (by fun_prop) continuous_const
  have hpos : ∀ s ∈ sphereΩ, 0 < 1 - ∑ i, s i ^ 2 := fun s hs => by
    simp only [sphereΩ, Set.mem_ofPred_eq] at hs; linarith
  have hcd : ContDiffOn ℝ ∞ sphereChart sphereΩ := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · intro s hs
      have h1 : ContDiffAt ℝ ∞ (fun s : U 3 => Real.sqrt (1 - ∑ i, s i ^ 2)) s :=
        ContDiffAt.sqrt (by fun_prop) (hpos s hs).ne'
      exact (h1.sub contDiffAt_const).contDiffWithinAt
    · change ContDiffOn ℝ ∞ (fun s : U 3 => s 0 ^ 2 - s 1 ^ 2) sphereΩ
      exact (by fun_prop : ContDiff ℝ ∞ fun s : U 3 => s 0 ^ 2 - s 1 ^ 2).contDiffOn
  refine ⟨hΩ, by simp [sphereΩ], hcd, ?_, ?_, isOpen_lt continuous_const (continuous_apply 0),
    by simp [sphereW, spherePoint, sphereMap], ?_⟩
  · funext i; fin_cases i <;> simp [sphereChart]
  · exact sphereChart_hasFDerivAt.fderiv
  · ext x
    simp only [Set.mem_inter_iff, sphereSurface, Set.mem_image, sphereW, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hx0⟩
      simp only [unitSphere, Set.mem_ofPred_eq, Fin.sum_univ_four] at hu
      have hx0' : 0 < u 0 := by simpa [sphereMap] using hx0
      refine ⟨![u 1, u 2, u 3], ?_, ?_⟩
      · simp only [sphereΩ, Set.mem_ofPred_eq, sum_three]
        simp; nlinarith [mul_pos hx0' hx0']
      · have hsq : Real.sqrt (1 - ∑ i, (![u 1, u 2, u 3] : U 3) i ^ 2) = u 0 := by
          have e : (1 : ℝ) - ∑ i, (![u 1, u 2, u 3] : U 3) i ^ 2 = u 0 ^ 2 := by
            rw [sum_three]; simp; linarith
          rw [e]
          exact Real.sqrt_sq hx0'.le
        funext i
        fin_cases i <;> simp [sphereA_symm_apply, sphereChart, spherePoint, sphereMap, hsq]
    · rintro ⟨s, hs, rfl⟩
      have h1 := hpos s hs
      refine ⟨⟨![Real.sqrt (1 - ∑ i, s i ^ 2), s 0, s 1, s 2], ?_, ?_⟩, ?_⟩
      · simp only [unitSphere, Set.mem_ofPred_eq, Fin.sum_univ_four]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three]
        rw [Real.sq_sqrt h1.le, sum_three]; simp; ring
      · funext i
        fin_cases i <;> simp [sphereA_symm_apply, sphereChart, spherePoint, sphereMap]
      · simp [sphereA_symm_apply, sphereChart, spherePoint, sphereMap, Real.sqrt_pos.mpr h1]

end ProjectiveFaces.PointwiseExamples
