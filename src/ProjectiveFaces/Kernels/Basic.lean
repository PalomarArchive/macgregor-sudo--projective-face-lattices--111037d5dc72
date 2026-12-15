module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Positive semidefinite symmetric operators

Elementary facts about symmetric operators `A` on a finite-dimensional real inner product space
`T` that are positive semidefinite, `⟨A x, x⟩ ≥ 0` for all `x`:

* `⟨A x, x⟩ = 0` forces `A x = 0`, so the kernel of a sum of two such operators is the
  intersection of their kernels;
* the largest value of the Rayleigh quotient is attained (`exists_top`);
* on the orthogonal complement of its kernel such an operator is bounded below by a positive
  multiple of the squared norm (`exists_pos_on_orthogonal_ker`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Kernels

open Module Metric Set
open scoped InnerProductSpace

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]

/-- An operator `A` is positive semidefinite if `⟨A x, x⟩ ≥ 0` for every `x`. (Symmetry is
assumed separately wherever it is used.) -/
def IsPSD (A : T →ₗ[ℝ] T) : Prop := ∀ x, 0 ≤ ⟪A x, x⟫_ℝ

/-- A nonzero, positive semidefinite operator with a nonzero kernel vector. -/
def IsSingularPSD (A : T →ₗ[ℝ] T) : Prop :=
  A ≠ 0 ∧ IsPSD A ∧ ∃ v : T, v ≠ 0 ∧ A v = 0

/-- For a symmetric positive semidefinite `A`, `⟨A x, x⟩ = 0` implies `A x = 0`. -/
theorem psd_apply_eq_zero {A : T →ₗ[ℝ] T} (hA : A.IsSymmetric) (hp : IsPSD A) {x : T}
    (hx : ⟪A x, x⟫_ℝ = 0) : A x = 0 := by
  set y := A x with hy
  change ⟪A x, x⟫_ℝ = 0 at hx
  set a := ‖y‖ ^ 2
  set b := ⟪A y, y⟫_ℝ
  have hb : 0 ≤ b := hp y
  by_contra hne
  have ha : 0 < a := by positivity
  set t := a / (b + 1)
  have ht : 0 < t := by positivity
  have key := hp (x - t • y)
  have hxy : ⟪A x, y⟫_ℝ = a := by rw [← hy, real_inner_self_eq_norm_sq]
  have hyx : ⟪A y, x⟫_ℝ = a := by rw [hA y x, ← hy, real_inner_self_eq_norm_sq]
  have hexp : ⟪A (x - t • y), x - t • y⟫_ℝ = - 2 * t * a + t ^ 2 * b := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hx, hxy, hyx]
    ring
  rw [hexp] at key
  have htb : t * b ≤ a := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-- The kernel of a sum of two symmetric positive semidefinite operators is the intersection of
their kernels. -/
theorem ker_add_of_psd {A B : T →ₗ[ℝ] T} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (pA : IsPSD A) (pB : IsPSD B) : LinearMap.ker (A + B) = LinearMap.ker A ⊓ LinearMap.ker B := by
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_inf, LinearMap.add_apply]
  constructor
  · intro h
    have h0 : ⟪A x, x⟫_ℝ + ⟪B x, x⟫_ℝ = 0 := by rw [← inner_add_left, h, inner_zero_left]
    have h1 := pA x
    have h2 := pB x
    exact ⟨psd_apply_eq_zero hA pA (by linarith), psd_apply_eq_zero hB pB (by linarith)⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

theorem isPSD_add {A B : T →ₗ[ℝ] T} (pA : IsPSD A) (pB : IsPSD B) : IsPSD (A + B) := by
  intro x
  simp only [LinearMap.add_apply, inner_add_left]
  exact add_nonneg (pA x) (pB x)

theorem isSymmetric_smul_id_sub {A : T →ₗ[ℝ] T} (hA : A.IsSymmetric) (μ : ℝ) :
    (μ • LinearMap.id - A).IsSymmetric := by
  intro x y
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, hA x y]

/-- A nonzero positive semidefinite symmetric operator has a vector with `⟨A x, x⟩ > 0`. -/
theorem psd_ne_zero_exists {A : T →ₗ[ℝ] T} (hA : A.IsSymmetric) (hp : IsPSD A) (h0 : A ≠ 0) :
    ∃ x, 0 < ⟪A x, x⟫_ℝ := by
  by_contra h
  push Not at h
  apply h0
  ext x
  exact psd_apply_eq_zero hA hp (le_antisymm (h x) (hp x))

/-- The quadratic form of an operator is bounded by a multiple of the squared norm. -/
theorem exists_bound (A : T →ₗ[ℝ] T) : ∃ β : ℝ, 0 ≤ β ∧ ∀ x, |⟪A x, x⟫_ℝ| ≤ β * ‖x‖ ^ 2 := by
  refine ⟨‖LinearMap.toContinuousLinearMap A‖, norm_nonneg _, fun x => ?_⟩
  calc |⟪A x, x⟫_ℝ| ≤ ‖A x‖ * ‖x‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖LinearMap.toContinuousLinearMap A‖ * ‖x‖) * ‖x‖ := by
        gcongr
        exact (LinearMap.toContinuousLinearMap A).le_opNorm x
    _ = _ := by ring

theorem continuous_quad (A : T →ₗ[ℝ] T) : Continuous fun x : T => ⟪A x, x⟫_ℝ :=
  (LinearMap.continuous_of_finiteDimensional A).inner continuous_id

theorem quad_smul (A : T →ₗ[ℝ] T) (c : ℝ) (x : T) :
    ⟪A (c • x), c • x⟫_ℝ = c ^ 2 * ⟪A x, x⟫_ℝ := by
  rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring

/-- The largest value of the Rayleigh quotient of an operator is attained: there is `μ` with
`⟨A x, x⟩ ≤ μ ‖x‖²` for all `x`, with equality at some nonzero `x`. -/
theorem exists_top [Nontrivial T] (A : T →ₗ[ℝ] T) :
    ∃ μ : ℝ, (∀ x, ⟪A x, x⟫_ℝ ≤ μ * ‖x‖ ^ 2) ∧ ∃ x : T, x ≠ 0 ∧ ⟪A x, x⟫_ℝ = μ * ‖x‖ ^ 2 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : T)
  have hne : (sphere (0 : T) 1).Nonempty := ⟨‖u‖⁻¹ • u, by simp [norm_smul, hu]⟩
  obtain ⟨x0, hx0, hmax⟩ := (isCompact_sphere (0 : T) 1).exists_isMaxOn hne
    (continuous_quad A).continuousOn
  have hn0 : ‖x0‖ = 1 := by simpa using hx0
  refine ⟨⟪A x0, x0⟫_ℝ, fun x => ?_, x0, ?_, by rw [hn0]; ring⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hmem : ‖x‖⁻¹ • x ∈ sphere (0 : T) 1 := by
      simp [norm_smul, hxn.ne']
    have h1 := hmax hmem
    simp only [Set.mem_ofPred_eq] at h1
    rw [quad_smul] at h1
    have : ⟪A x, x⟫_ℝ = ‖x‖ ^ 2 * (‖x‖⁻¹ ^ 2 * ⟪A x, x⟫_ℝ) := by
      field_simp
    rw [this]
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖x‖)
    linarith
  · intro h; rw [h] at hn0; simp at hn0

/-- On the orthogonal complement of its kernel, a symmetric positive semidefinite operator is
bounded below by a positive multiple of the squared norm. -/
theorem exists_pos_on_orthogonal_ker {Q : T →ₗ[ℝ] T} (hQ : Q.IsSymmetric) (hp : IsPSD Q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ (LinearMap.ker Q)ᗮ, δ * ‖x‖ ^ 2 ≤ ⟪Q x, x⟫_ℝ := by
  set W := (LinearMap.ker Q)ᗮ
  by_cases hW : ∃ u ∈ W, u ≠ 0
  · obtain ⟨u, huW, hu⟩ := hW
    set S := sphere (0 : T) 1 ∩ (W : Set T)
    have hSc : IsCompact S := (isCompact_sphere 0 1).inter_right (Submodule.isClosed_orthogonal _)
    have hSne : S.Nonempty :=
      ⟨‖u‖⁻¹ • u, by simp [norm_smul, hu], W.smul_mem _ huW⟩
    obtain ⟨x0, ⟨hx0s, hx0W⟩, hmin⟩ := hSc.exists_isMinOn hSne (continuous_quad Q).continuousOn
    have hn0 : ‖x0‖ = 1 := by simpa using hx0s
    have hx0ne : x0 ≠ 0 := by intro h; rw [h] at hn0; simp at hn0
    have hpos : 0 < ⟪Q x0, x0⟫_ℝ := by
      rcases (hp x0).lt_or_eq with h | h
      · exact h
      · exfalso
        have hk : x0 ∈ LinearMap.ker Q := psd_apply_eq_zero hQ hp h.symm
        have := Submodule.inner_right_of_mem_orthogonal hk hx0W
        exact hx0ne (inner_self_eq_zero.mp this)
    refine ⟨_, hpos, fun x hx => ?_⟩
    rcases eq_or_ne x 0 with rfl | hxne
    · simp
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    have hmem : ‖x‖⁻¹ • x ∈ S := ⟨by simp [norm_smul, hxn.ne'], W.smul_mem _ hx⟩
    have h1 := hmin hmem
    simp only [Set.mem_ofPred_eq] at h1
    rw [quad_smul] at h1
    have : ⟪Q x, x⟫_ℝ = ‖x‖ ^ 2 * (‖x‖⁻¹ ^ 2 * ⟪Q x, x⟫_ℝ) := by
      field_simp
    rw [this]
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖x‖)
    linarith
  · push Not at hW
    refine ⟨1, one_pos, fun x hx => ?_⟩
    rw [hW x hx]; simp

end ProjectiveFaces.Kernels
