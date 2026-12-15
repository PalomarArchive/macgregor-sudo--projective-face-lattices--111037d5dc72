module

public import ProjectiveFaces.Clifford.General
public import ProjectiveFaces.Canonical
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Proposition 6.3 for pencils of symmetric matrices

The matrix form of `pencilCoreGeneral`, with the conditions written exactly as the shared
definitions `SingularPSD`, `CondI` and `CondII` write them for the pencil of a local graph: a
linear space `L` of real symmetric `m × m` matrices such that every nonzero singular positive
semidefinite member has a kernel of dimension `k` and these kernels cover `ℝ^m`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Clifford

open Module ProjectiveFaces.Kernels ProjectiveFaces.SpinBasic CompositionAlgebra Matrix
open ProjectiveFacesTargets (U SingularPSD)
open scoped InnerProductSpace Quaternion

variable {m : ℕ}

/-- The coordinate identification of `ℝ^m` with the Euclidean space. -/
abbrev euc (m : ℕ) : U m ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
  (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm

theorem toEuclideanLin_euc (A : Matrix (Fin m) (Fin m) ℝ) (v : U m) :
    A.toEuclideanLin (euc m v) = euc m (A *ᵥ v) := rfl

theorem inner_toEuclideanLin_euc (A : Matrix (Fin m) (Fin m) ℝ) (v : U m) :
    ⟪A.toEuclideanLin (euc m v), euc m v⟫_ℝ = v ⬝ᵥ (A *ᵥ v) := by
  rw [toEuclideanLin_euc, EuclideanSpace.inner_eq_star_dotProduct]
  simp

theorem ker_toEuclideanLin (A : Matrix (Fin m) (Fin m) ℝ) :
    LinearMap.ker A.toEuclideanLin = (LinearMap.ker A.mulVecLin).map (euc m : U m →ₗ[ℝ] _) := by
  ext u
  rw [LinearMap.mem_ker, Submodule.mem_map]
  constructor
  · intro h
    refine ⟨(euc m).symm u, ?_, by simp⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have : A.toEuclideanLin (euc m ((euc m).symm u)) = 0 := by simpa using h
    rw [toEuclideanLin_euc] at this
    simpa using this
  · rintro ⟨v, hv, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    simp [hv]

theorem isSingularPSD_toEuclideanLin_iff {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    IsSingularPSD A.toEuclideanLin ↔ SingularPSD A := by
  have hpsd : IsPSD A.toEuclideanLin ↔ A.PosSemidef := by
    rw [← Matrix.isPositive_toEuclideanLin_iff, LinearMap.IsPositive]
    simp only [Matrix.isSymmetric_toEuclideanLin_iff, hA, true_and, RCLike.re_to_real]
    rfl
  have h0 : A.toEuclideanLin ≠ 0 ↔ A ≠ 0 := by
    rw [ne_eq, ne_eq, LinearEquiv.map_eq_zero_iff]
  constructor
  · rintro ⟨hne, hp, u, hu, hAu⟩
    refine ⟨h0.mp hne, hpsd.mp hp, (euc m).symm u, by simpa using hu, ?_⟩
    have : A.toEuclideanLin (euc m ((euc m).symm u)) = 0 := by simpa using hAu
    rw [toEuclideanLin_euc] at this
    simpa using this
  · rintro ⟨hne, hp, v, hv, hAv⟩
    exact ⟨h0.mpr hne, hpsd.mpr hp, euc m v, by simpa using hv,
      by rw [toEuclideanLin_euc, hAv, map_zero]⟩

/-- **Proposition 6.3 (linear-algebra core), matrix form.** Let `L` be a linear space of real
symmetric `m × m` matrices such that (i) every nonzero singular positive semidefinite member of
`L` has a kernel of dimension `k`, and (ii) every `v ∈ ℝ^m` is killed by such a member. Then
`m = 2k`, `k ∈ {1, 2, 4, 8}`, `dim L = k + 2`, and for `D = ℝ, ℂ, ℍ, 𝕆` of real dimension `k`
there are linear isomorphisms `σ : ℝ^m ≃ D²` and `Λ : Herm₂(D) ≃ L` with
`vᵀ Λ(h) v = tr(h J(σ v))` for all `h` and `v`, where `J(x, y) = s s* = (|x|², |y|², y x̄)` and the
trace pairing `hpair` is `tr(h n) = a a' + b b' + 2 ⟨z, w⟩`. -/
theorem pencilCoreMatrix (L : Submodule ℝ (Matrix (Fin m) (Fin m) ℝ))
    (hsym : ∀ A ∈ L, A.IsHermitian) {k : ℕ}
    (hi : ∀ Q ∈ L, SingularPSD Q → finrank ℝ (LinearMap.ker Q.mulVecLin) = k)
    (hii : ∀ v : U m, ∃ Q ∈ L, SingularPSD Q ∧ Q *ᵥ v = 0) :
    m = 2 * k ∧ (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8) ∧ finrank ℝ L = k + 2 ∧
      ((∃ (σ : U m ≃ₗ[ℝ] ℝ × ℝ) (Λ : Herm2 ℝ ≃ₗ[ℝ] L),
          ∀ h v, v ⬝ᵥ ((Λ h : Matrix (Fin m) (Fin m) ℝ) *ᵥ v) = hpair h (J (σ v))) ∨
        (∃ (σ : U m ≃ₗ[ℝ] ℂ × ℂ) (Λ : Herm2 ℂ ≃ₗ[ℝ] L),
          ∀ h v, v ⬝ᵥ ((Λ h : Matrix (Fin m) (Fin m) ℝ) *ᵥ v) = hpair h (J (σ v))) ∨
        (∃ (σ : U m ≃ₗ[ℝ] ℍ[ℝ] × ℍ[ℝ]) (Λ : Herm2 ℍ[ℝ] ≃ₗ[ℝ] L),
          ∀ h v, v ⬝ᵥ ((Λ h : Matrix (Fin m) (Fin m) ℝ) *ᵥ v) = hpair h (J (σ v))) ∨
        (∃ (σ : U m ≃ₗ[ℝ] Octonion × Octonion) (Λ : Herm2 Octonion ≃ₗ[ℝ] L),
          ∀ h v, v ⬝ᵥ ((Λ h : Matrix (Fin m) (Fin m) ℝ) *ᵥ v) = hpair h (J (σ v)))) := by
  set Ψ : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _) :=
    (Matrix.toEuclideanLin : Matrix (Fin m) (Fin m) ℝ ≃ₗ[ℝ] _).toLinearMap
  have hΨ : Function.Injective Ψ := Matrix.toEuclideanLin.injective
  set L' := L.map Ψ
  have hmem' : ∀ {A'}, A' ∈ L' ↔ ∃ A ∈ L, Ψ A = A' := fun {A'} => Submodule.mem_map
  have hsym' : ∀ A' ∈ L', A'.IsSymmetric := by
    intro A' hA'
    obtain ⟨A, hA, rfl⟩ := hmem'.mp hA'
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (hsym A hA)
  have hi' : KernelDim L' k := by
    intro Q' hQ' hs
    obtain ⟨Q, hQ, rfl⟩ := hmem'.mp hQ'
    have hk := hi Q hQ ((isSingularPSD_toEuclideanLin_iff (hsym Q hQ)).mp hs)
    change finrank ℝ (LinearMap.ker Q.toEuclideanLin) = k
    rw [ker_toEuclideanLin, LinearEquiv.finrank_map_eq, hk]
  have hii' : KernelCover L' := by
    intro u
    obtain ⟨Q, hQ, hs, hQv⟩ := hii ((euc m).symm u)
    refine ⟨Ψ Q, hmem'.mpr ⟨Q, hQ, rfl⟩,
      (isSingularPSD_toEuclideanLin_iff (hsym Q hQ)).mpr hs, ?_⟩
    have := toEuclideanLin_euc Q ((euc m).symm u)
    rw [LinearEquiv.apply_symm_apply, hQv, map_zero] at this
    exact this
  obtain ⟨hm, hk, hdim, hcases⟩ := pencilCoreGeneral hsym' hi' hii'
  set e : L ≃ₗ[ℝ] L' := Submodule.equivMapOfInjective _ hΨ L
  have he : ∀ A : L, ((e A : L') : _) = Ψ A := fun _ => rfl
  have transport : ∀ {C : Type} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
      [SMulCommClass ℝ C C] [CompositionAlgebra C],
      (∃ (σ : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] C × C) (Λ : Herm2 C ≃ₗ[ℝ] L'),
        ∀ h t, ⟪((Λ h : L') : _ →ₗ[ℝ] _) t, t⟫_ℝ = hpair h (J (σ t))) →
      ∃ (σ : U m ≃ₗ[ℝ] C × C) (Λ : Herm2 C ≃ₗ[ℝ] L),
        ∀ h v, v ⬝ᵥ ((Λ h : Matrix (Fin m) (Fin m) ℝ) *ᵥ v) = hpair h (J (σ v)) := by
    intro C _ _ _ _ _ ⟨σ', Λ', hΛ'⟩
    refine ⟨(euc m).trans σ', Λ'.trans e.symm, fun h v => ?_⟩
    rw [← inner_toEuclideanLin_euc]
    have : (((Λ'.trans e.symm) h : L) : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin =
        ((Λ' h : L') : _) := by
      change Ψ _ = _
      rw [← he]; simp
    rw [this, hΛ']
    rfl
  refine ⟨by rw [← hm]; simp, hk, by rw [← hdim, e.finrank_eq], ?_⟩
  rcases hcases with h | h | h | h
  · exact Or.inl (transport h)
  · exact Or.inr (Or.inl (transport h))
  · exact Or.inr (Or.inr (Or.inl (transport h)))
  · exact Or.inr (Or.inr (Or.inr (transport h)))

end ProjectiveFaces.Clifford
