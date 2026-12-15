module

public import CompositionAlgebras.Composition.Classification
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Compositions of quadratic forms and Hurwitz's theorem

Let `X`, `Y`, `Z` be finite-dimensional real inner product spaces of the same dimension and let
`μ : X → Y → Z` be bilinear with `‖μ x y‖ = ‖x‖ ‖y‖`. Choosing unit vectors `x₀ ∈ X`, `y₀ ∈ Y`,
the maps `S x = μ x y₀` and `T y = μ x₀ y` are linear isometric equivalences onto `Z`, and
`S x ∗ T y = μ x y` defines on `Z` a unital product with unit `μ x₀ y₀` whose norm is
multiplicative. This is the standard passage from a composition of quadratic forms to a unital
algebra (Baez, *The octonions*, Bull. AMS 39 (2002), §2.4). Hurwitz's theorem in its
classification form (Hurwitz 1898; Baez §1.1, Theorem 1; Conway–Smith, *On quaternions and
octonions*) then identifies `Z` isometrically with `ℝ`, `ℂ`, `ℍ` or `𝕆`.

The classification itself is imported: `CompositionAlgebra.hurwitz_classification` of the package
albert-sequential-measurements v3.0.1 (`4bdf217`), adapted there from ehrlich-b/composition-algebras.
This file only supplies the bridge from bilinear compositions on inner product spaces.

The norm on each of the four models is the square root of the norm form `CompositionAlgebra.nf`
of the dependency (the sum of squares of the real coordinates); statements use `nf` directly.

## Main results

* `unitalClassification`: a nonzero finite-dimensional real inner product space with a unital
  bilinear product satisfying `‖a b‖ = ‖a‖ ‖b‖` is isometrically isomorphic, as a unital algebra,
  to one of `ℝ`, `ℂ`, `ℍ`, `𝕆` (Hurwitz's theorem, part (ii) of the paper's quoted statement).
* `normalizeIsotope`: the two unit maps are isometric equivalences and the transported product is
  unital and norm-multiplicative.
* `compositionClassification`: the isotope of a composition is one of the four models, with the
  chosen unit pair sent to `1`.
* `compositionDim`: the common dimension is `1`, `2`, `4` or `8` (part (i)).
-/

@[expose] public section

noncomputable section

namespace ProjectiveFaces.Hurwitz

open CompositionAlgebra Module
open scoped Quaternion

/-! ### A unital norm-multiplicative product as a composition algebra -/

/-- A unital bilinear product on an inner product space with multiplicative
norm. -/
structure UnitalData (Z : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] where
  /-- The product. -/
  m : Z →ₗ[ℝ] Z →ₗ[ℝ] Z
  /-- The unit. -/
  e : Z
  e_mul : ∀ z, m e z = z
  mul_e : ∀ z, m z e = z
  norm_m : ∀ a b, ‖m a b‖ = ‖a‖ * ‖b‖

namespace UnitalData

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- The underlying space of `Z`, regarded as an algebra with the product of `P`. -/
def Carrier (_P : UnitalData Z) : Type _ := Z

variable (P : UnitalData Z)

instance : AddCommGroup P.Carrier := inferInstanceAs (AddCommGroup Z)
instance : Module ℝ P.Carrier := inferInstanceAs (Module ℝ Z)

/-- The identity of the underlying space, from the carrier to `Z`. -/
def equiv : P.Carrier ≃ₗ[ℝ] Z := LinearEquiv.refl ℝ Z

instance : Mul P.Carrier := ⟨fun a b => P.equiv.symm (P.m (P.equiv a) (P.equiv b))⟩
instance : One P.Carrier := ⟨P.equiv.symm P.e⟩

theorem equiv_mul (a b : P.Carrier) : P.equiv (a * b) = P.m (P.equiv a) (P.equiv b) :=
  P.equiv.apply_symm_apply _

theorem equiv_one : P.equiv 1 = P.e := P.equiv.apply_symm_apply _

instance : NonAssocRing P.Carrier where
  __ := (inferInstance : AddCommGroup P.Carrier)
  mul := (· * ·)
  one := 1
  left_distrib a b c := P.equiv.injective (by simp [equiv_mul])
  right_distrib a b c := P.equiv.injective (by simp [equiv_mul])
  zero_mul a := P.equiv.injective (by simp [equiv_mul])
  mul_zero a := P.equiv.injective (by simp [equiv_mul])
  one_mul a := P.equiv.injective (by simp [equiv_mul, equiv_one, P.e_mul])
  mul_one a := P.equiv.injective (by simp [equiv_mul, equiv_one, P.mul_e])

instance : IsScalarTower ℝ P.Carrier P.Carrier where
  smul_assoc r x y := P.equiv.injective (by simp [equiv_mul])

instance : SMulCommClass ℝ P.Carrier P.Carrier where
  smul_comm r x y := P.equiv.injective (by simp [equiv_mul])

instance : CompositionAlgebra P.Carrier where
  B := (innerₗ Z).compl₁₂ P.equiv.toLinearMap P.equiv.toLinearMap
  B_symm x y := by simp [real_inner_comm]
  B_pos x hx := by
    simpa using real_inner_self_pos.mpr (P.equiv.map_ne_zero_iff.mpr hx)
  B_comp x y := by
    simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, innerₗ_apply_apply,
      real_inner_self_eq_norm_sq, equiv_mul, P.norm_m]
    ring

theorem nf_carrier (z : P.Carrier) : nf z = ‖P.equiv z‖ ^ 2 := by
  change (innerₗ Z).compl₁₂ P.equiv.toLinearMap P.equiv.toLinearMap z z = _
  simp

instance [h : FiniteDimensional ℝ Z] : FiniteDimensional ℝ P.Carrier := h
instance [h : Nontrivial Z] : Nontrivial P.Carrier := h

/-- Transport of a composition-algebra isomorphism out of the carrier. -/
theorem iso_props {D : Type*} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D]
    [SMulCommClass ℝ D D] [CompositionAlgebra D] {g : P.Carrier ≃ₗ[ℝ] D} (hg : IsCompIso g) :
    ∃ f : Z ≃ₗ[ℝ] D, (∀ z, nf (f z) = ‖z‖ ^ 2) ∧ (∀ a b, f (P.m a b) = f a * f b) ∧ f P.e = 1 := by
  refine ⟨P.equiv.symm.trans g, fun z => ?_, fun a b => ?_, ?_⟩
  · rw [LinearEquiv.trans_apply, hg.map_nf, nf_carrier, LinearEquiv.apply_symm_apply]
  · simp only [LinearEquiv.trans_apply, ← hg.map_mul]
    congr 1
  · rw [LinearEquiv.trans_apply, ← hg.map_one]
    congr 1

end UnitalData

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- **Hurwitz's theorem, unital form** (Hurwitz 1898; Baez, *The octonions*, §1.1, Theorem 1;
paper Theorem 2.5(ii)). A nonzero finite-dimensional real inner product space `Z` with a bilinear
product `m` having a two-sided unit `e` and satisfying `‖m a b‖ = ‖a‖ ‖b‖` is isomorphic to `ℝ`,
`ℂ`, `ℍ` or `𝕆` by a linear isomorphism `f` that carries the product to the product, `e` to `1`
and the squared norm to the norm form `nf`. Associativity is not assumed. -/
theorem unitalClassification [Nontrivial Z] (m : Z →ₗ[ℝ] Z →ₗ[ℝ] Z) (e : Z)
    (he_mul : ∀ z, m e z = z) (hmul_e : ∀ z, m z e = z)
    (hm : ∀ a b, ‖m a b‖ = ‖a‖ * ‖b‖) :
    (∃ f : Z ≃ₗ[ℝ] ℝ, (∀ z, nf (f z) = ‖z‖ ^ 2) ∧ (∀ a b, f (m a b) = f a * f b) ∧ f e = 1) ∨
    (∃ f : Z ≃ₗ[ℝ] ℂ, (∀ z, nf (f z) = ‖z‖ ^ 2) ∧ (∀ a b, f (m a b) = f a * f b) ∧ f e = 1) ∨
    (∃ f : Z ≃ₗ[ℝ] ℍ[ℝ], (∀ z, nf (f z) = ‖z‖ ^ 2) ∧ (∀ a b, f (m a b) = f a * f b) ∧
      f e = 1) ∨
    (∃ f : Z ≃ₗ[ℝ] Octonion, (∀ z, nf (f z) = ‖z‖ ^ 2) ∧ (∀ a b, f (m a b) = f a * f b) ∧
      f e = 1) := by
  let P : UnitalData Z := ⟨m, e, he_mul, hmul_e, hm⟩
  rcases hurwitz_classification (C := P.Carrier) with ⟨g, hg⟩ | ⟨g, hg⟩ | ⟨g, hg⟩ | ⟨g, hg⟩
  · exact Or.inl (P.iso_props hg)
  · exact Or.inr (Or.inl (P.iso_props hg))
  · exact Or.inr (Or.inr (Or.inl (P.iso_props hg)))
  · exact Or.inr (Or.inr (Or.inr (P.iso_props hg)))

/-! ### The two unit maps -/

/-- `x ↦ μ x y₀` as a linear isometry, for a unit vector `y₀`. -/
def rightUnitIsometry (μ : X →ₗ[ℝ] Y →ₗ[ℝ] Z) (hμ : ∀ x y, ‖μ x y‖ = ‖x‖ * ‖y‖) (y₀ : Y)
    (hy₀ : ‖y₀‖ = 1) : X →ₗᵢ[ℝ] Z where
  toLinearMap := μ.flip y₀
  norm_map' x := by simp [hμ, hy₀]

/-- `y ↦ μ x₀ y` as a linear isometry, for a unit vector `x₀`. -/
def leftUnitIsometry (μ : X →ₗ[ℝ] Y →ₗ[ℝ] Z) (hμ : ∀ x y, ‖μ x y‖ = ‖x‖ * ‖y‖) (x₀ : X)
    (hx₀ : ‖x₀‖ = 1) : Y →ₗᵢ[ℝ] Z where
  toLinearMap := μ x₀
  norm_map' y := by simp [hμ, hx₀]

/-- **Normalization of a composition to a unital product** (Baez, *The octonions*, §2.4).
For finite-dimensional real inner product spaces `X`, `Y`, `Z` with
`dim X = dim Z = dim Y`, a bilinear `μ` with `‖μ x y‖ = ‖x‖ ‖y‖`, and unit vectors `x₀`, `y₀`:
the maps `S x = μ x y₀` and `T y = μ x₀ y` are linear isometric equivalences onto `Z`, and the
product `a ∗ b = μ (S⁻¹ a) (T⁻¹ b)` on `Z` is norm-multiplicative with two-sided unit
`μ x₀ y₀`. -/
theorem normalizeIsotope (hXZ : finrank ℝ X = finrank ℝ Z) (hYZ : finrank ℝ Y = finrank ℝ Z)
    (μ : X →ₗ[ℝ] Y →ₗ[ℝ] Z) (hμ : ∀ x y, ‖μ x y‖ = ‖x‖ * ‖y‖)
    (x₀ : X) (y₀ : Y) (hx₀ : ‖x₀‖ = 1) (hy₀ : ‖y₀‖ = 1) :
    ∃ (S : X ≃ₗᵢ[ℝ] Z) (T : Y ≃ₗᵢ[ℝ] Z), (∀ x, S x = μ x y₀) ∧ (∀ y, T y = μ x₀ y) ∧
      (∀ a b, ‖μ (S.symm a) (T.symm b)‖ = ‖a‖ * ‖b‖) ∧
      (∀ b, μ (S.symm (μ x₀ y₀)) (T.symm b) = b) ∧
      (∀ a, μ (S.symm a) (T.symm (μ x₀ y₀)) = a) := by
  let S := (rightUnitIsometry μ hμ y₀ hy₀).toLinearIsometryEquiv hXZ
  let T := (leftUnitIsometry μ hμ x₀ hx₀).toLinearIsometryEquiv hYZ
  have hS : ∀ x, S x = μ x y₀ := fun x => rfl
  have hT : ∀ y, T y = μ x₀ y := fun y => rfl
  refine ⟨S, T, hS, hT, fun a b => by simp [hμ], fun b => ?_, fun a => ?_⟩
  · have : S.symm (μ x₀ y₀) = x₀ := by rw [← hS, S.symm_apply_apply]
    rw [this, ← hT, T.apply_symm_apply]
  · have : T.symm (μ x₀ y₀) = y₀ := by rw [← hT, T.symm_apply_apply]
    rw [this, ← hS, S.apply_symm_apply]

/-- **Hurwitz's theorem for compositions of quadratic forms, normalized** (Hurwitz 1898; Baez, *The
octonions*, §1.1 Theorem 1 and §2.4; paper Theorem 2.5 as used in the proof of Theorem 4.5). For
finite-dimensional real inner product spaces `X`, `Y`, `Z` of the same dimension, a bilinear
`μ : X → Y → Z` with `‖μ x y‖ = ‖x‖ ‖y‖` and unit vectors `x₀ ∈ X`, `y₀ ∈ Y`, there are linear
isometric equivalences `S : X ≃ Z`, `T : Y ≃ Z` with `S x = μ x y₀`, `T y = μ x₀ y`, and in one of
the four cases `D = ℝ, ℂ, ℍ, 𝕆` a linear isomorphism `f : Z ≃ D` carrying the squared norm to the
norm form `nf`, with `f (μ x y) = f (S x) * f (T y)` for all `x, y` and `f (μ x₀ y₀) = 1`. -/
theorem compositionClassification (hXZ : finrank ℝ X = finrank ℝ Z)
    (hYZ : finrank ℝ Y = finrank ℝ Z)
    (μ : X →ₗ[ℝ] Y →ₗ[ℝ] Z) (hμ : ∀ x y, ‖μ x y‖ = ‖x‖ * ‖y‖)
    (x₀ : X) (y₀ : Y) (hx₀ : ‖x₀‖ = 1) (hy₀ : ‖y₀‖ = 1) :
    ∃ (S : X ≃ₗᵢ[ℝ] Z) (T : Y ≃ₗᵢ[ℝ] Z), (∀ x, S x = μ x y₀) ∧ (∀ y, T y = μ x₀ y) ∧
      ((∃ f : Z ≃ₗ[ℝ] ℝ, (∀ z, nf (f z) = ‖z‖ ^ 2) ∧
          (∀ x y, f (μ x y) = f (S x) * f (T y)) ∧ f (μ x₀ y₀) = 1) ∨
        (∃ f : Z ≃ₗ[ℝ] ℂ, (∀ z, nf (f z) = ‖z‖ ^ 2) ∧
          (∀ x y, f (μ x y) = f (S x) * f (T y)) ∧ f (μ x₀ y₀) = 1) ∨
        (∃ f : Z ≃ₗ[ℝ] ℍ[ℝ], (∀ z, nf (f z) = ‖z‖ ^ 2) ∧
          (∀ x y, f (μ x y) = f (S x) * f (T y)) ∧ f (μ x₀ y₀) = 1) ∨
        (∃ f : Z ≃ₗ[ℝ] Octonion, (∀ z, nf (f z) = ‖z‖ ^ 2) ∧
          (∀ x y, f (μ x y) = f (S x) * f (T y)) ∧ f (μ x₀ y₀) = 1)) := by
  obtain ⟨S, T, hS, hT, hnorm, he_mul, hmul_e⟩ :=
    normalizeIsotope hXZ hYZ μ hμ x₀ y₀ hx₀ hy₀
  have hZ : Nontrivial Z := by
    refine ⟨⟨μ x₀ y₀, 0, fun h => ?_⟩⟩
    have := hμ x₀ y₀
    rw [h, hx₀, hy₀, norm_zero] at this
    norm_num at this
  let m : Z →ₗ[ℝ] Z →ₗ[ℝ] Z :=
    (μ.compl₂ (T.symm.toLinearEquiv.toLinearMap)).comp S.symm.toLinearEquiv.toLinearMap
  have hm : ∀ a b, m a b = μ (S.symm a) (T.symm b) := fun a b => rfl
  have key : ∀ x y, m (S x) (T y) = μ x y := by
    intro x y; rw [hm, S.symm_apply_apply, T.symm_apply_apply]
  refine ⟨S, T, hS, hT, ?_⟩
  rcases unitalClassification m (μ x₀ y₀) (fun z => (hm _ _).trans (he_mul z))
      (fun z => (hm _ _).trans (hmul_e z)) (fun a b => (congrArg norm (hm a b)).trans (hnorm a b)) with
    ⟨f, h1, h2, h3⟩ | ⟨f, h1, h2, h3⟩ | ⟨f, h1, h2, h3⟩ | ⟨f, h1, h2, h3⟩
  · exact Or.inl ⟨f, h1, fun x y => by rw [← h2, key], h3⟩
  · exact Or.inr (Or.inl ⟨f, h1, fun x y => by rw [← h2, key], h3⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨f, h1, fun x y => by rw [← h2, key], h3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨f, h1, fun x y => by rw [← h2, key], h3⟩))

/-- A finite-dimensional real inner product space of positive dimension has a unit vector. -/
theorem exists_norm_eq_one {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (h : 0 < finrank ℝ W) : ∃ w : W, ‖w‖ = 1 := by
  have : Nontrivial W := Module.finrank_pos_iff.mp h
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  exact ⟨(‖w‖⁻¹ : ℝ) • w, by simpa using norm_smul_inv_norm (𝕜 := ℝ) hw⟩

/-- **Hurwitz's theorem, dimension form** (Hurwitz 1898, p. 309 and pp. 312–314; paper
Theorem 2.5(i)). If finite-dimensional real inner product spaces `X`, `Y`, `Z` have the same
positive dimension `d` and a bilinear `μ : X → Y → Z` satisfies `‖μ x y‖ = ‖x‖ ‖y‖`, then
`d = 1, 2, 4` or `8`. -/
theorem compositionDim (hXZ : finrank ℝ X = finrank ℝ Z) (hYZ : finrank ℝ Y = finrank ℝ Z)
    (hpos : 0 < finrank ℝ Z) (μ : X →ₗ[ℝ] Y →ₗ[ℝ] Z) (hμ : ∀ x y, ‖μ x y‖ = ‖x‖ * ‖y‖) :
    finrank ℝ Z = 1 ∨ finrank ℝ Z = 2 ∨ finrank ℝ Z = 4 ∨ finrank ℝ Z = 8 := by
  obtain ⟨x₀, hx₀⟩ := exists_norm_eq_one (W := X) (hXZ ▸ hpos)
  obtain ⟨y₀, hy₀⟩ := exists_norm_eq_one (W := Y) (hYZ ▸ hpos)
  obtain ⟨S, T, -, -, h⟩ := compositionClassification hXZ hYZ μ hμ x₀ y₀ hx₀ hy₀
  rcases h with ⟨f, -⟩ | ⟨f, -⟩ | ⟨f, -⟩ | ⟨f, -⟩
  · exact Or.inl (f.finrank_eq.trans Real.finrank_comp)
  · exact Or.inr (Or.inl (f.finrank_eq.trans Complex.finrank_comp))
  · exact Or.inr (Or.inr (Or.inl (f.finrank_eq.trans Quaternion.finrank_comp)))
  · exact Or.inr (Or.inr (Or.inr (f.finrank_eq.trans Octonion.finrank_comp)))

end ProjectiveFaces.Hurwitz
