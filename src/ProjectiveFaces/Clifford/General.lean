module

public import ProjectiveFaces.Clifford.Core
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Proposition 6.3 without the identity in the pencil

`pencilCore` assumes that the identity lies in the pencil. In general (i) and (ii) give a
positive definite member `P` (`Kernels.definiteFromCover`); new coordinates `σ₀` in which `P`
becomes the identity (`exists_normalizing`, from the spectral theorem) and the congruence
`A ↦ σ₀⁻ᵀ A σ₀⁻¹` (`conjL`) reduce the general case to `pencilCore` (`pencilCoreGeneral`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace ProjectiveFaces.Clifford

open Module ProjectiveFaces.Kernels ProjectiveFaces.Halving ProjectiveFaces.SpinBasic
  CompositionAlgebra
open scoped InnerProductSpace Quaternion

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]

/-- **Normalizing a positive definite operator.** For symmetric positive definite `P` there are
coordinates `σ₀ : T ≃ ℝⁿ` with `⟨P x, y⟩ = ⟨σ₀ x, σ₀ y⟩`. -/
theorem exists_normalizing {P : T →ₗ[ℝ] T} (hP : P.IsSymmetric)
    (hpos : ∀ x, x ≠ 0 → 0 < ⟪P x, x⟫_ℝ) :
    ∃ σ₀ : T ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ T)),
      ∀ x y, ⟪P x, y⟫_ℝ = ⟪σ₀ x, σ₀ y⟫_ℝ := by
  set n := finrank ℝ T
  set b := hP.eigenvectorBasis (rfl : finrank ℝ T = n)
  set lam : Fin n → ℝ := fun i => hP.eigenvalues rfl i
  have hPb : ∀ i, P (b i) = lam i • b i := by
    intro i
    have := hP.apply_eigenvectorBasis (rfl : finrank ℝ T = n) i
    simpa [lam, b] using this
  have hlam : ∀ i, 0 < lam i := by
    intro i
    have h := hpos (b i) (b.orthonormal.ne_zero i)
    rw [hPb, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i] at h
    simpa using h
  set σL : T →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x => WithLp.toLp 2 (fun i => Real.sqrt (lam i) * ⟪b i, x⟫_ℝ)
      map_add' := fun x y => by
        ext i; simp [inner_add_right, mul_add]
      map_smul' := fun c x => by
        ext i; simp [real_inner_smul_right]; ring }
  have hinner : ∀ x y, ⟪P x, y⟫_ℝ = ⟪σL x, σL y⟫_ℝ := by
    intro x y
    rw [PiLp.inner_apply, ← b.sum_inner_mul_inner (P x) y]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ⟪P x, b i⟫_ℝ = lam i * ⟪b i, x⟫_ℝ := by
      rw [hP, hPb, real_inner_smul_right, real_inner_comm (b i) x]
    simp only [σL, LinearMap.coe_mk, AddHom.coe_mk, h1]
    rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
    simp only [RCLike.re_to_real]
    have hs := Real.mul_self_sqrt (hlam i).le
    calc lam i * ⟪b i, x⟫_ℝ * ⟪b i, y⟫_ℝ
        = (Real.sqrt (lam i) * Real.sqrt (lam i)) * ⟪b i, x⟫_ℝ * ⟪b i, y⟫_ℝ := by rw [hs]
      _ = _ := by ring
  have hinj : Function.Injective σL := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    have h := hinner x x
    rw [LinearMap.mem_ker.mp hx, inner_zero_left] at h
    exact (hpos x hx0).ne' h
  have hsurj : Function.Surjective σL := by
    rwa [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    simp [n]
  exact ⟨LinearEquiv.ofBijective σL ⟨hinj, hsurj⟩, hinner⟩

section Transport

variable {T' : Type*} [NormedAddCommGroup T'] [InnerProductSpace ℝ T'] [FiniteDimensional ℝ T']

/-- The congruence `A ↦ σ₀⁻ᵀ A σ₀⁻¹`, which carries the quadratic form of `A` to that of the
image in the new coordinates. -/
def conjL (σ₀ : T ≃ₗ[ℝ] T') : (T →ₗ[ℝ] T) →ₗ[ℝ] (T' →ₗ[ℝ] T') where
  toFun A := LinearMap.adjoint (σ₀.symm : T' →ₗ[ℝ] T) ∘ₗ A ∘ₗ (σ₀.symm : T' →ₗ[ℝ] T)
  map_add' A B := by simp [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c A := by simp [LinearMap.smul_comp, LinearMap.comp_smul]

variable (σ₀ : T ≃ₗ[ℝ] T')

theorem conjL_inner (A : T →ₗ[ℝ] T) (u w : T') :
    ⟪conjL σ₀ A u, w⟫_ℝ = ⟪A (σ₀.symm u), σ₀.symm w⟫_ℝ := by
  simp only [conjL, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
  rw [LinearMap.adjoint_inner_left]
  rfl

theorem conjL_inner' (A : T →ₗ[ℝ] T) (x : T) :
    ⟪A x, x⟫_ℝ = ⟪conjL σ₀ A (σ₀ x), σ₀ x⟫_ℝ := by
  rw [conjL_inner, LinearEquiv.symm_apply_apply]

theorem conjL_apply_eq_zero_iff (A : T →ₗ[ℝ] T) (u : T') :
    conjL σ₀ A u = 0 ↔ A (σ₀.symm u) = 0 := by
  constructor
  · intro h
    apply ext_inner_right ℝ
    intro x
    have := conjL_inner σ₀ A u (σ₀ x)
    rw [h, inner_zero_left, LinearEquiv.symm_apply_apply] at this
    rw [inner_zero_left, ← this]
  · intro h
    apply ext_inner_right ℝ
    intro w
    rw [conjL_inner, h, inner_zero_left, inner_zero_left]

theorem conjL_injective : Function.Injective (conjL σ₀) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro A hA
  ext x
  have := (conjL_apply_eq_zero_iff σ₀ A (σ₀ x)).mp (by rw [LinearMap.mem_ker.mp hA]; rfl)
  simpa using this

theorem conjL_isSymmetric {A : T →ₗ[ℝ] T} (hA : A.IsSymmetric) :
    (conjL σ₀ A).IsSymmetric := by
  intro u w
  rw [conjL_inner, ← real_inner_comm u, conjL_inner, hA]
  exact real_inner_comm _ _

theorem conjL_isPSD_iff (A : T →ₗ[ℝ] T) : IsPSD (conjL σ₀ A) ↔ IsPSD A := by
  constructor
  · intro h x; rw [conjL_inner' σ₀]; exact h _
  · intro h u; rw [conjL_inner]; exact h _

theorem ker_conjL (A : T →ₗ[ℝ] T) :
    LinearMap.ker (conjL σ₀ A) = (LinearMap.ker A).map (σ₀ : T →ₗ[ℝ] T') := by
  ext u
  rw [LinearMap.mem_ker, conjL_apply_eq_zero_iff, Submodule.mem_map]
  constructor
  · intro h; exact ⟨σ₀.symm u, h, by simp⟩
  · rintro ⟨x, hx, rfl⟩; simpa using hx

theorem finrank_ker_conjL (A : T →ₗ[ℝ] T) :
    finrank ℝ (LinearMap.ker (conjL σ₀ A)) = finrank ℝ (LinearMap.ker A) := by
  rw [ker_conjL]
  exact LinearEquiv.finrank_map_eq σ₀ _

theorem conjL_isSingularPSD_iff (A : T →ₗ[ℝ] T) :
    IsSingularPSD (conjL σ₀ A) ↔ IsSingularPSD A := by
  constructor
  · rintro ⟨h0, hp, v, hv, hAv⟩
    refine ⟨fun h => h0 (by rw [h, map_zero]), (conjL_isPSD_iff σ₀ A).mp hp, σ₀.symm v,
      by simpa using hv, (conjL_apply_eq_zero_iff σ₀ A v).mp hAv⟩
  · rintro ⟨h0, hp, v, hv, hAv⟩
    refine ⟨fun h => h0 (conjL_injective σ₀ (by rw [h, map_zero])),
      (conjL_isPSD_iff σ₀ A).mpr hp, σ₀ v, by simpa using hv, ?_⟩
    rw [conjL_apply_eq_zero_iff, LinearEquiv.symm_apply_apply]; exact hAv

end Transport

/-- **Proposition 6.3 (linear-algebra core).** Let `L` be a linear space of symmetric operators
on a finite-dimensional real inner product space `T` (equivalently, of symmetric bilinear forms
`(x, y) ↦ ⟨A x, y⟩`), such that (i) every nonzero singular positive semidefinite member of `L`
has a kernel of dimension `k`, and (ii) every vector of `T` lies in the kernel of such a member.
Then `dim T = 2k`, `k ∈ {1, 2, 4, 8}`, `dim L = k + 2`, and for `D = ℝ, ℂ, ℍ, 𝕆` of real
dimension `k` there are linear isomorphisms `σ : T ≃ D²` and `Λ : Herm₂(D) ≃ L` with
`⟨Λ(h) t, t⟩ = tr(h J(σ t))` for all `h`, `t`. Here `J(x, y) = s s* = (|x|², |y|², y x̄)` and the
trace pairing is `hpair`. In other words, the quadratic map `T → L*` dual to the pencil is `J`
in suitable coordinates. -/
theorem pencilCoreGeneral {L : Submodule ℝ (T →ₗ[ℝ] T)} (hsym : ∀ A ∈ L, A.IsSymmetric)
    {k : ℕ} (hi : KernelDim L k) (hii : KernelCover L) :
    finrank ℝ T = 2 * k ∧ (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8) ∧ finrank ℝ L = k + 2 ∧
      ((∃ (σ : T ≃ₗ[ℝ] ℝ × ℝ) (Λ : Herm2 ℝ ≃ₗ[ℝ] L),
          ∀ h t, ⟪((Λ h : L) : T →ₗ[ℝ] T) t, t⟫_ℝ = hpair h (J (σ t))) ∨
        (∃ (σ : T ≃ₗ[ℝ] ℂ × ℂ) (Λ : Herm2 ℂ ≃ₗ[ℝ] L),
          ∀ h t, ⟪((Λ h : L) : T →ₗ[ℝ] T) t, t⟫_ℝ = hpair h (J (σ t))) ∨
        (∃ (σ : T ≃ₗ[ℝ] ℍ[ℝ] × ℍ[ℝ]) (Λ : Herm2 ℍ[ℝ] ≃ₗ[ℝ] L),
          ∀ h t, ⟪((Λ h : L) : T →ₗ[ℝ] T) t, t⟫_ℝ = hpair h (J (σ t))) ∨
        (∃ (σ : T ≃ₗ[ℝ] Octonion × Octonion) (Λ : Herm2 Octonion ≃ₗ[ℝ] L),
          ∀ h t, ⟪((Λ h : L) : T →ₗ[ℝ] T) t, t⟫_ℝ = hpair h (J (σ t)))) := by
  obtain ⟨P, hPL, hPpos⟩ := definiteFromCover hsym hi hii
  obtain ⟨σ₀, hσ₀⟩ := exists_normalizing (hsym _ hPL) hPpos
  set L' := L.map (conjL σ₀)
  have hmem' : ∀ {A'}, A' ∈ L' ↔ ∃ A ∈ L, conjL σ₀ A = A' := fun {A'} => Submodule.mem_map
  have hsym' : ∀ A' ∈ L', A'.IsSymmetric := by
    intro A' hA'
    obtain ⟨A, hA, rfl⟩ := hmem'.mp hA'
    exact conjL_isSymmetric σ₀ (hsym A hA)
  have hid' : LinearMap.id ∈ L' := by
    refine hmem'.mpr ⟨P, hPL, LinearMap.ext fun u => ext_inner_right ℝ fun w => ?_⟩
    rw [conjL_inner, hσ₀]
    simp
  have hi' : KernelDim L' k := by
    intro Q' hQ' hs
    obtain ⟨Q, hQ, rfl⟩ := hmem'.mp hQ'
    rw [finrank_ker_conjL]
    exact hi Q hQ ((conjL_isSingularPSD_iff σ₀ Q).mp hs)
  have hii' : KernelCover L' := by
    intro v
    obtain ⟨Q, hQ, hs, hQv⟩ := hii (σ₀.symm v)
    exact ⟨conjL σ₀ Q, hmem'.mpr ⟨Q, hQ, rfl⟩, (conjL_isSingularPSD_iff σ₀ Q).mpr hs,
      (conjL_apply_eq_zero_iff σ₀ Q v).mpr hQv⟩
  obtain ⟨hm, hk, hdim, hcases⟩ := pencilCore hsym' hid' hi' hii'
  set e : L ≃ₗ[ℝ] L' := Submodule.equivMapOfInjective _ (conjL_injective σ₀) L
  have he : ∀ A : L, ((e A : L') : _) = conjL σ₀ A := fun _ => rfl
  have transport : ∀ {C : Type} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
      [SMulCommClass ℝ C C] [CompositionAlgebra C],
      (∃ (σ : EuclideanSpace ℝ (Fin (finrank ℝ T)) ≃ₗ[ℝ] C × C) (Λ : Herm2 C ≃ₗ[ℝ] L'),
        ∀ h t, ⟪((Λ h : L') : _ →ₗ[ℝ] _) t, t⟫_ℝ = hpair h (J (σ t))) →
      ∃ (σ : T ≃ₗ[ℝ] C × C) (Λ : Herm2 C ≃ₗ[ℝ] L),
        ∀ h t, ⟪((Λ h : L) : T →ₗ[ℝ] T) t, t⟫_ℝ = hpair h (J (σ t)) := by
    intro C _ _ _ _ _ ⟨σ', Λ', hΛ'⟩
    refine ⟨σ₀.trans σ', Λ'.trans e.symm, fun h t => ?_⟩
    rw [conjL_inner' σ₀]
    have : conjL σ₀ (((Λ'.trans e.symm) h : L) : T →ₗ[ℝ] T) = ((Λ' h : L') : _) := by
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
