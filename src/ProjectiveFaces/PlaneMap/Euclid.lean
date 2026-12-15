module

public import ProjectiveFaces.Hurwitz
public import ProjectiveFaces.Scalar

/-!
# From a composition of positive definite quadratic forms to a coefficient algebra

A positive definite real quadratic form `Q` on `M` makes `M` an inner product space whose squared
norm is `Q` (`QSp Q hQ`, a type synonym of `M`). Hurwitz's theorem for a bilinear map
`μ : X × Y → Z` with `q_Z(μ(x, y)) = q_X(x) q_Y(y)` (`ProjectiveFaces.Hurwitz.compositionClassification`)
then identifies `Z`, with the product `μ(x, y₀) ⋆ μ(x₀, y) = μ(x, y)` for unit vectors `x₀`, `y₀`,
with one of `ℝ, ℂ, ℍ, 𝕆`. Composed with the coefficient embeddings of `ProjectiveFaces.Scalar`
this gives an isometric linear injection `F : Z → Coef` onto `coef d`, `d ∈ {1, 2, 4, 8}`,
with `F(μ(x, y)) = F(μ(x, y₀)) F(μ(x₀, y))` (`compositionCoef`). The passage from a composition of
quadratic forms to a unital algebra by two unit vectors is standard (Baez, *The octonions*,
Bull. AMS 39 (2002), §2.4); Hurwitz's theorem is Hurwitz, *Über die Composition der quadratischen
Formen von beliebig vielen Variabeln* (1898).
-/

@[expose] public section

namespace ProjectiveFaces.PlaneMap

open Module CompositionAlgebra ProjectiveFaces.Scalar ProjectiveFacesTargets

section QSp

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- `M` with the inner product whose squared norm is the positive definite quadratic form `Q`. -/
def QSp (Q : QuadraticForm ℝ M) (_hQ : Q.PosDef) : Type _ := M

variable (Q : QuadraticForm ℝ M) (hQ : Q.PosDef)

instance : AddCommGroup (QSp Q hQ) := inferInstanceAs (AddCommGroup M)
instance : Module ℝ (QSp Q hQ) := inferInstanceAs (Module ℝ M)
instance [FiniteDimensional ℝ M] : FiniteDimensional ℝ (QSp Q hQ) :=
  inferInstanceAs (FiniteDimensional ℝ M)

/-- The identity of `M`, as a linear equivalence onto `QSp Q hQ`. -/
def toQ : M ≃ₗ[ℝ] QSp Q hQ := LinearEquiv.refl ℝ M

include hQ in
theorem posDef_nonneg (x : M) : 0 ≤ Q x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (hQ x hx).le

noncomputable instance : InnerProductSpace.Core ℝ (QSp Q hQ) where
  inner x y := QuadraticMap.associated (R := ℝ) Q ((toQ Q hQ).symm x) ((toQ Q hQ).symm y)
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial]
    exact QuadraticMap.associated_isSymm ℝ Q _ _
  re_inner_nonneg x := by
    simp only [RCLike.re_to_real, QuadraticMap.associated_eq_self_apply]
    exact posDef_nonneg Q hQ _
  add_left x y z := by simp only [map_add, LinearMap.add_apply]
  smul_left x y r := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply, star_trivial]
  definite x hx := by
    rw [QuadraticMap.associated_eq_self_apply] at hx
    by_contra hne
    exact (hQ _ hne).ne' hx

noncomputable instance : NormedAddCommGroup (QSp Q hQ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

noncomputable instance : InnerProductSpace ℝ (QSp Q hQ) := InnerProductSpace.ofCore _

theorem norm_sq_toQ (x : M) : ‖toQ Q hQ x‖ ^ 2 = Q x := by
  rw [@norm_sq_eq_re_inner ℝ]
  change QuadraticMap.associated (R := ℝ) Q x x = Q x
  exact QuadraticMap.associated_eq_self_apply ℝ Q x

theorem norm_toQ (x : M) : ‖toQ Q hQ x‖ = Real.sqrt (Q x) := by
  rw [← norm_sq_toQ Q hQ, Real.sqrt_sq (norm_nonneg _)]

end QSp

section Coef

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- One of Hurwitz's four cases, composed with its coefficient embedding. -/
theorem coef_of_case {D : Type*} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D]
    [SMulCommClass ℝ D D] [CompositionAlgebra D] {d : ℕ} (emb : CoefEmb D d)
    {A B : Type*} (μ : A → B → Z) (S : A → Z) (T : B → Z) (u : Z)
    (f : Z ≃ₗ[ℝ] D) (hnf : ∀ z, nf (f z) = ‖z‖ ^ 2) (hmul : ∀ x y, f (μ x y) = f (S x) * f (T y))
    (hone : f u = 1) :
    ∃ F : Z →ₗ[ℝ] Coef, Function.Injective F ∧ Set.range F = coef d ∧
      (∀ z, csq (F z) = ‖z‖ ^ 2) ∧ F u = cone ∧ ∀ x y, F (μ x y) = cmul (F (S x)) (F (T y)) := by
  refine ⟨emb.toLin ∘ₗ f.toLinearMap, emb.injective.comp f.injective, ?_, fun z => ?_, ?_,
    fun x y => ?_⟩
  · rw [LinearMap.coe_comp, Set.range_comp, LinearEquiv.coe_coe, f.surjective.range_eq, Set.image_univ,
      emb.range_eq]
  · simp [emb.map_nf, hnf]
  · simp [hone, emb.map_one]
  · simp [hmul, emb.map_mul]

end Coef

section Compose

variable {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
  [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]

/-- **The algebra of a composition of quadratic forms** (Theorem 4.5, first part). Let
`q_X, q_Y, q_Z` be positive definite quadratic forms on spaces of a common positive dimension and
`μ : X × Y → Z` bilinear with `q_Z(μ(x, y)) = q_X(x) q_Y(y)`. For any `x₀`, `y₀` with
`q_X(x₀) = q_Y(y₀) = 1` there are `d ∈ {1, 2, 4, 8}`, the common dimension, and a linear injection
`F : Z → Coef` onto `coef d` (a copy of `ℝ, ℂ, ℍ` or `𝕆`) with `|F z|² = q_Z(z)`,
`F(μ(x₀, y₀)) = 1` and `F(μ(x, y)) = F(μ(x, y₀)) F(μ(x₀, y))` for all `x`, `y`. -/
theorem compositionCoef (QX : QuadraticForm ℝ X) (QY : QuadraticForm ℝ Y)
    (QZ : QuadraticForm ℝ Z) (hX : QX.PosDef) (hY : QY.PosDef) (hZ : QZ.PosDef)
    (hXZ : finrank ℝ X = finrank ℝ Z) (hYZ : finrank ℝ Y = finrank ℝ Z)
    (hpos : 0 < finrank ℝ Z) (μ : X →ₗ[ℝ] Y →ₗ[ℝ] Z) (hμ : ∀ x y, QZ (μ x y) = QX x * QY y)
    (x₀ : X) (y₀ : Y) (hx₀ : QX x₀ = 1) (hy₀ : QY y₀ = 1) :
    ∃ d : ℕ, (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) ∧ finrank ℝ Z = d ∧
      ∃ F : Z →ₗ[ℝ] Coef, Function.Injective F ∧ Set.range F = coef d ∧
        (∀ z, csq (F z) = QZ z) ∧ F (μ x₀ y₀) = cone ∧
        ∀ x y, F (μ x y) = cmul (F (μ x y₀)) (F (μ x₀ y)) := by
  -- transport to the inner product spaces of the three forms
  let eX := toQ QX hX
  let eY := toQ QY hY
  let eZ := toQ QZ hZ
  let μ' : QSp QX hX →ₗ[ℝ] QSp QY hY →ₗ[ℝ] QSp QZ hZ :=
    ((μ.compl₂ eY.symm.toLinearMap).compr₂ eZ.toLinearMap) ∘ₗ eX.symm.toLinearMap
  have hμ' : ∀ a b, μ' a b = eZ (μ (eX.symm a) (eY.symm b)) := fun _ _ => rfl
  have hnorm : ∀ a b, ‖μ' a b‖ = ‖a‖ * ‖b‖ := by
    intro a b
    have h1 : ‖μ' a b‖ ^ 2 = (‖a‖ * ‖b‖) ^ 2 := by
      rw [hμ', norm_sq_toQ, hμ, mul_pow]
      rw [show a = eX (eX.symm a) from (eX.apply_symm_apply a).symm,
        show b = eY (eY.symm b) from (eY.apply_symm_apply b).symm, norm_sq_toQ, norm_sq_toQ]
      simp
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
  have hfX : finrank ℝ (QSp QX hX) = finrank ℝ (QSp QZ hZ) := by
    rw [← eX.finrank_eq, ← eZ.finrank_eq, hXZ]
  have hfY : finrank ℝ (QSp QY hY) = finrank ℝ (QSp QZ hZ) := by
    rw [← eY.finrank_eq, ← eZ.finrank_eq, hYZ]
  have hpos' : 0 < finrank ℝ (QSp QZ hZ) := by rwa [← eZ.finrank_eq]
  have hnx : ‖eX x₀‖ = 1 := by rw [norm_toQ, hx₀, Real.sqrt_one]
  have hny : ‖eY y₀‖ = 1 := by rw [norm_toQ, hy₀, Real.sqrt_one]
  have hdim := ProjectiveFaces.Hurwitz.compositionDim hfX hfY hpos' μ' hnorm
  obtain ⟨S, T, hS, hT, hcase⟩ :=
    ProjectiveFaces.Hurwitz.compositionClassification hfX hfY μ' hnorm (eX x₀) (eY y₀) hnx hny
  -- the common conclusion for one case
  have key : ∀ {d : ℕ}, finrank ℝ Z = d → (∃ F : QSp QZ hZ →ₗ[ℝ] Coef, Function.Injective F ∧
      Set.range F = coef d ∧ (∀ z, csq (F z) = ‖z‖ ^ 2) ∧ F (μ' (eX x₀) (eY y₀)) = cone ∧
      ∀ a b, F (μ' a b) = cmul (F (S a)) (F (T b))) →
      ∃ F : Z →ₗ[ℝ] Coef, Function.Injective F ∧ Set.range F = coef d ∧
        (∀ z, csq (F z) = QZ z) ∧ F (μ x₀ y₀) = cone ∧
        ∀ x y, F (μ x y) = cmul (F (μ x y₀)) (F (μ x₀ y)) := by
    intro d _ ⟨F, hinj, hrange, hcsq, hone, hmul⟩
    refine ⟨F ∘ₗ eZ.toLinearMap, hinj.comp eZ.injective, ?_, fun z => ?_, ?_, fun x y => ?_⟩
    · rw [LinearMap.coe_comp, Set.range_comp, LinearEquiv.coe_coe, eZ.surjective.range_eq, Set.image_univ,
        hrange]
    · simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hcsq]
      exact norm_sq_toQ QZ hZ z
    · simpa [hμ'] using hone
    · have := hmul (eX x) (eY y)
      simp only [hμ', hS, hT] at this
      simpa [hμ'] using this
  have hZd := eZ.finrank_eq
  rcases hcase with ⟨f, hnf, hmul, hone⟩ | ⟨f, hnf, hmul, hone⟩ | ⟨f, hnf, hmul, hone⟩ |
      ⟨f, hnf, hmul, hone⟩
  · have hd : finrank ℝ Z = 1 := by
      rw [hZd, f.finrank_eq]; simp
    exact ⟨1, Or.inl rfl, hd, key hd (coef_of_case embReal _ _ _ _ f hnf hmul hone)⟩
  · have hd : finrank ℝ Z = 2 := by
      rw [hZd, f.finrank_eq]; simp
    exact ⟨2, Or.inr (Or.inl rfl), hd, key hd (coef_of_case embComplex _ _ _ _ f hnf hmul hone)⟩
  · have hd : finrank ℝ Z = 4 := by
      rw [hZd, f.finrank_eq]; exact Quaternion.finrank_eq_four
    exact ⟨4, Or.inr (Or.inr (Or.inl rfl)), hd,
      key hd (coef_of_case embQuat _ _ _ _ f hnf hmul hone)⟩
  · have hd : finrank ℝ Z = 8 := by
      rw [hZd, f.finrank_eq]; exact Octonion.finrank_comp
    exact ⟨8, Or.inr (Or.inr (Or.inr rfl)), hd,
      key hd (coef_of_case embOct _ _ _ _ f hnf hmul hone)⟩

end Compose

end ProjectiveFaces.PlaneMap
