module

public import ProjectiveFaces.PlaneMap.Euclid
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Angles read from a composition of quadratic forms

Let `q_X, q_Y, q_Z` be positive definite quadratic forms and `μ : X × Y → Z` bilinear with
`q_Z(μ(x, y)) = q_X(x) q_Y(y)`, and `dim Y = dim Z`. For nonzero `s, t ∈ X` the maps
`μ_s = μ(s, ·)` and `μ_t` are similarities of ratios `√q_X(s)`, `√q_X(t)`, so
`A = μ_s⁻¹ μ_t` is a similarity of ratio `ρ = √(q_X(t)/q_X(s))`. With `R = A/ρ` orthogonal for
`b_Y`:
`|det A|^{1/d} = ρ`, `b_Y(y, R y) = cos θ · q_Y(y)` and `tr R = d cos θ`, where `θ` is the angle
between `s` and `t` for `b_X` and `cos θ = b_X(s, t)/√(q_X(s) q_X(t))` (`angleFormulas`).
Here `b_X`, `b_Y` are the polarizations `QuadraticMap.associated`, with `b(x, x) = q(x)`.

This is the algebraic part of the corollary after Proposition 4.3 of the paper. That a composition
of quadratic forms makes each `μ_x` a similarity is classical (Hurwitz, *Über die Composition der
quadratischen Formen von beliebig vielen Variabeln*, 1898).
-/

@[expose] public section

namespace ProjectiveFaces.Angles

open Module QuadraticMap
open ProjectiveFaces.PlaneMap (QSp toQ norm_sq_toQ norm_toQ posDef_nonneg)

section Polar

variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]

/-- **Polarization of a scaling identity.** If `Q₂(f x) = c Q₁(x)` for a linear `f`, then the
polar forms satisfy `b₂(f x, f x') = c b₁(x, x')`. -/
theorem associated_of_scale (Q₁ : QuadraticForm ℝ M) (Q₂ : QuadraticForm ℝ N) (f : M →ₗ[ℝ] N)
    (c : ℝ) (hf : ∀ x, Q₂ (f x) = c * Q₁ x) (x x' : M) :
    associated Q₂ (f x) (f x') = c * associated Q₁ x x' := by
  simp only [associated_apply]
  rw [← map_add, hf, hf, hf, mul_smul_comm]
  congr 1
  ring

end Polar

section Angle

variable {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup Z] [Module ℝ Z]
  {QX : QuadraticForm ℝ X} {QY : QuadraticForm ℝ Y} {QZ : QuadraticForm ℝ Z}
  {μ : X →ₗ[ℝ] Y →ₗ[ℝ] Z}

/-- For `x ≠ 0` the map `μ_x = μ(x, ·)` is injective. -/
theorem injective_slice (hμ : ∀ x y, QZ (μ x y) = QX x * QY y) (hX : QX.PosDef)
    (hY : QY.PosDef) {x : X} (hx : x ≠ 0) : Function.Injective (μ x) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  by_contra hne
  have h1 := hμ x y
  rw [hy, QuadraticMap.map_zero] at h1
  have h2 := mul_pos (hX x hx) (hY y hne)
  linarith

/-- **The quotient `μ_s⁻¹ μ_t`.** If `dim Y = dim Z` and `s ≠ 0`, there is exactly one linear
`A : Y → Y` with `μ_s ∘ A = μ_t`. -/
theorem existsUnique_quotient [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z]
    (hμ : ∀ x y, QZ (μ x y) = QX x * QY y) (hX : QX.PosDef) (hY : QY.PosDef)
    (hdim : finrank ℝ Y = finrank ℝ Z) {s : X} (hs : s ≠ 0) (t : X) :
    ∃! A : Y →ₗ[ℝ] Y, ∀ y, μ s (A y) = μ t y := by
  set E := (μ s).linearEquivOfInjective (injective_slice hμ hX hY hs) hdim
  have hE : ∀ w, μ s w = E w := fun w => rfl
  refine ⟨E.symm.toLinearMap ∘ₗ μ t, fun y => ?_, fun B hB => ?_⟩
  · simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hE,
      LinearEquiv.apply_symm_apply]
  · ext y
    apply injective_slice hμ hX hY hs
    simp only [hB, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hE,
      LinearEquiv.apply_symm_apply]

omit [AddCommGroup Z] [Module ℝ Z] in
/-- The cosine of the angle between `s` and `t` in the Euclidean structure of `q_X` is
`b_X(s, t)/√(q_X(s) q_X(t))`. -/
theorem cos_angle_eq (hX : QX.PosDef) (s t : X) :
    Real.cos (InnerProductGeometry.angle (toQ QX hX s) (toQ QX hX t)) =
      associated QX s t / √(QX s * QX t) := by
  rw [InnerProductGeometry.cos_angle, norm_toQ, norm_toQ,
    ← Real.sqrt_mul (posDef_nonneg QX hX s)]
  rfl

/-- The determinant of a linear map preserving a positive definite form is `±1`. -/
theorem abs_det_eq_one [FiniteDimensional ℝ Y] (hY : QY.PosDef) {R : Y →ₗ[ℝ] Y}
    (hR : ∀ y, QY (R y) = QY y) : |LinearMap.det R| = 1 := by
  set W := QSp QY hY
  set e := toQ QY hY
  set R' : W →ₗ[ℝ] W := (e : Y →ₗ[ℝ] W) ∘ₗ R ∘ₗ (e.symm : W →ₗ[ℝ] Y)
  have hdet : LinearMap.det R' = LinearMap.det R := LinearMap.det_conj R e
  have hn : ∀ w, ‖R' w‖ = ‖w‖ := by
    intro w
    have h1 : ‖R' w‖ ^ 2 = ‖w‖ ^ 2 := by
      have hw : w = e (e.symm w) := (e.apply_symm_apply w).symm
      have : R' w = e (R (e.symm w)) := rfl
      rw [this, norm_sq_toQ, hR]
      conv_rhs => rw [hw]
      rw [norm_sq_toQ]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  let L : W →ₗᵢ[ℝ] W := { toLinearMap := R', norm_map' := hn }
  let Le := L.toLinearIsometryEquiv rfl
  let b := stdOrthonormalBasis ℝ W
  have hcomp : (R' : W → W) ∘ b = b.map Le := by
    ext i
    simp [Le, L]
  have key : LinearMap.det R' = b.toBasis.det (b.map Le) := by
    have := b.toBasis.det_comp R' b.toBasis
    rw [Basis.det_self, mul_one, OrthonormalBasis.coe_toBasis, hcomp] at this
    exact this.symm
  rw [← hdet, key]
  rcases b.det_to_matrix_orthonormalBasis_real (b.map Le) with h | h <;> rw [h] <;> norm_num

/-- The trace of a linear map `R` with `b_Y(y, R y) = c q_Y(y)` for all `y` is `d c`,
`d = dim Y` (sum over a `b_Y`-orthonormal basis). -/
theorem trace_eq_of_associated [FiniteDimensional ℝ Y] (hY : QY.PosDef) {R : Y →ₗ[ℝ] Y} {c : ℝ}
    (hR : ∀ y, associated QY y (R y) = c * QY y) :
    LinearMap.trace ℝ Y R = finrank ℝ Y * c := by
  set W := QSp QY hY
  set e := toQ QY hY
  have htr : LinearMap.trace ℝ W (e.conj R) = LinearMap.trace ℝ Y R := LinearMap.trace_conj' R e
  let b := stdOrthonormalBasis ℝ W
  rw [← htr, LinearMap.trace_eq_sum_inner _ b]
  have hterm : ∀ i, inner ℝ (b i) (e.conj R (b i)) = c := by
    intro i
    have h1 : inner ℝ (b i) (e.conj R (b i)) = associated QY (e.symm (b i)) (R (e.symm (b i))) :=
      rfl
    rw [h1, hR]
    have h2 : QY (e.symm (b i)) = ‖b i‖ ^ 2 := by
      rw [← norm_sq_toQ QY hY, LinearEquiv.apply_symm_apply]
    rw [h2, b.orthonormal.1 i]
    ring
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [LinearEquiv.finrank_eq e]

/-- **The angle and trace formulas** (corollary after Proposition 4.3, algebraic part). Let
`q_Z(μ(x, y)) = q_X(x) q_Y(y)` with `q_X`, `q_Y` positive definite, let `s, t ∈ X` be nonzero
and `A : Y → Y` linear with `μ_s ∘ A = μ_t` (that is, `A = μ_s⁻¹ μ_t`). Put
`ρ = √(q_X(t)/q_X(s))`, `R = A/ρ`, `d = dim Y` and `c = b_X(s, t)/√(q_X(s) q_X(t))`. Then
`ρ > 0`, `ρ² = q_X(t)/q_X(s)`, `q_Y(A y) = ρ² q_Y(y)`, `R` preserves `q_Y` (is orthogonal for
`b_Y`), `|det A| = ρ^d` and `|det A|^{1/d} = ρ` when `d > 0`, `b_Y(y, R y) = c q_Y(y)`,
`tr R = d c`, and `c = cos θ` for the angle `θ` between `s` and `t` in the Euclidean structure
of `q_X`. -/
theorem angleFormulas [FiniteDimensional ℝ Y] (hμ : ∀ x y, QZ (μ x y) = QX x * QY y)
    (hX : QX.PosDef) (hY : QY.PosDef) {s t : X} (hs : s ≠ 0) (ht : t ≠ 0) {A : Y →ₗ[ℝ] Y}
    (hA : ∀ y, μ s (A y) = μ t y) :
    0 < √(QX t / QX s) ∧ √(QX t / QX s) ^ 2 = QX t / QX s ∧
    (∀ y, QY (A y) = QX t / QX s * QY y) ∧
    (∀ y, QY ((√(QX t / QX s))⁻¹ • A y) = QY y) ∧
    |LinearMap.det A| = √(QX t / QX s) ^ finrank ℝ Y ∧
    (0 < finrank ℝ Y → |LinearMap.det A| ^ (1 / (finrank ℝ Y : ℝ)) = √(QX t / QX s)) ∧
    (∀ y, associated QY y ((√(QX t / QX s))⁻¹ • A y) =
      associated QX s t / √(QX s * QX t) * QY y) ∧
    LinearMap.trace ℝ Y ((√(QX t / QX s))⁻¹ • A) =
      finrank ℝ Y * (associated QX s t / √(QX s * QX t)) ∧
    Real.cos (InnerProductGeometry.angle (toQ QX hX s) (toQ QX hX t)) =
      associated QX s t / √(QX s * QX t) := by
  have ha := hX s hs
  have hb := hX t ht
  set a := QX s
  set b := QX t
  set r := √(b / a) with hr_def
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos hb ha)
  have hr2 : r ^ 2 = b / a := Real.sq_sqrt (div_pos hb ha).le
  have hQA : ∀ y, QY (A y) = b / a * QY y := by
    intro y
    have h1 := hμ s (A y)
    rw [hA, hμ] at h1
    field_simp
    linarith
  have hQR : ∀ y, QY (r⁻¹ • A y) = QY y := by
    intro y
    rw [QuadraticMap.map_smul, hQA, ← hr2, smul_eq_mul]
    field_simp
  -- `r a = √(a b)`
  have hra : r * a = √(a * b) := by
    have : a * b = b / a * a ^ 2 := by field_simp
    rw [this, Real.sqrt_mul (div_pos hb ha).le, Real.sqrt_sq ha.le]
  have hassoc : ∀ y, associated QY y (r⁻¹ • A y) =
      associated QX s t / √(QX s * QX t) * QY y := by
    intro y
    have h1 := associated_of_scale QY QZ (μ s) a (fun y => hμ s y) y (A y)
    have h2 := associated_of_scale QX QZ (μ.flip y) (QY y)
      (fun x => by rw [LinearMap.flip_apply, hμ, mul_comm]) s t
    simp only [LinearMap.flip_apply] at h2
    rw [hA, h2] at h1
    rw [LinearMap.map_smul, smul_eq_mul, ← hra]
    have hb' : associated QY y (A y) = QY y * associated QX s t / a := by
      field_simp
      linarith
    rw [hb']
    field_simp
  -- determinant
  have hdetR : |LinearMap.det (r⁻¹ • A)| = 1 := abs_det_eq_one hY hQR
  have hdetA : |LinearMap.det A| = r ^ finrank ℝ Y := by
    have hAr : A = r • (r⁻¹ • A) := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    rw [hAr, LinearMap.det_smul, abs_mul, hdetR, mul_one, abs_pow, abs_of_pos hr]
  refine ⟨hr, hr2, hQA, hQR, hdetA, fun hd => ?_, hassoc,
    trace_eq_of_associated hY hassoc, cos_angle_eq hX s t⟩
  rw [hdetA, one_div, Real.pow_rpow_inv_natCast hr.le hd.ne']

/-- If `t = λ s`, then `A = μ_s⁻¹ μ_t = λ I` (the case `t = ±s` of the paper: `R = ±I`). -/
theorem quotient_of_smul {s t : X} (lam : ℝ) (hts : t = lam • s) {A : Y →ₗ[ℝ] Y}
    (hinj : Function.Injective (μ s)) (hA : ∀ y, μ s (A y) = μ t y) :
    A = lam • LinearMap.id := by
  ext y
  apply hinj
  rw [hA, hts]
  simp

end Angle

end ProjectiveFaces.Angles
